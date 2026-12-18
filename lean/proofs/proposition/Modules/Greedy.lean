import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

namespace DBF6

open Finset

/-- Count incidences first by request, then by possible choice. -/
theorem many_hits {α β : Type*} (R : Finset α) (E : Finset β) (hit : α → β → Prop)
    [∀ r e, Decidable (hit r e)] (m : ℕ) (hm : 0 < m) (hr : 0 < R.card)
    (he : E.card ≤ 16 * m * m)
    (hh : ∀ r ∈ R, m * m ≤ 32 * (E.filter (hit r)).card) :
    ∃ e ∈ E, R.card ≤ 512 * (R.filter (fun r => hit r e)).card := by
  have hm2 := Nat.mul_pos hm hm
  obtain ⟨r, hr'⟩ := card_pos.mp hr
  have hE : E.Nonempty := by
    have h := hh r hr'
    have : (E.filter (hit r)).card ≤ E.card := card_filter_le _ _
    exact card_pos.mp (by omega)
  obtain ⟨e, he', hmax⟩ :=
    exists_max_image E (fun f => (R.bipartiteBelow hit f).card) hE
  refine ⟨e, he', ?_⟩
  apply Nat.le_of_mul_le_mul_right _ hm2
  calc
    R.card * (m * m) = ∑ _r ∈ R, m * m := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ r ∈ R, 32 * (E.bipartiteAbove hit r).card := sum_le_sum hh
    _ = 32 * ∑ f ∈ E, (R.bipartiteBelow hit f).card := by
      rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ 32 * ∑ _f ∈ E, (R.bipartiteBelow hit e).card :=
      Nat.mul_le_mul_left _ (sum_le_sum hmax)
    _ = 32 * (E.card * (R.bipartiteBelow hit e).card) := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ 32 * (16 * m * m * (R.bipartiteBelow hit e).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
    _ = 512 * (R.filter (fun r => hit r e)).card * (m * m) := by
      unfold bipartiteBelow
      ring

/-- The relation on consecutive counts implies a halving in every 512 steps. -/
theorem greedy {α : Type*} (m : ℕ) (hm : 0 < m) (P : ℕ → α → Prop)
    (count : α → ℕ) (start : α) (h0 : P 0 start) (hc : count start ≤ 2 ^ (8 * m))
    (step : ∀ k < 32768 * m, ∀ G, P k G → 0 < count G →
      ∃ H, P (k + 1) H ∧ 512 * count H ≤ 511 * count G) :
    ∃ k ≤ 32768 * m, ∃ G, P k G ∧ count G = 0 := by
  by_contra h
  have pos (k : ℕ) (hk : k ≤ 32768 * m) (G : α) (hg : P k G) : 0 < count G :=
    Nat.pos_of_ne_zero fun hz => h ⟨k, hk, G, hg, hz⟩
  have block (k : ℕ) (G : α) (hg : P k G) (i : ℕ) (hi : k + i ≤ 32768 * m) :
      ∃ H, P (k + i) H ∧ 512 * count H + i * count H ≤ 512 * count G := by
    induction i with
    | zero => exact ⟨G, hg, by simp⟩
    | succ i ih =>
      obtain ⟨H, hH, hcost⟩ := ih (by omega)
      obtain ⟨J, hJ, hcut⟩ := step (k + i) (by omega) H hH (pos _ (by omega) _ hH)
      have hmono := Nat.mul_le_mul_left i (show count J ≤ count H by omega)
      refine ⟨J, hJ, ?_⟩
      rw [Nat.succ_mul i]
      omega
  have blocks (b : ℕ) (hb : b ≤ 64 * m) :
      ∃ G, P (512 * b) G ∧ 2 ^ b * count G ≤ count start := by
    induction b with
    | zero => exact ⟨start, h0, by simp⟩
    | succ b ih =>
      obtain ⟨G, hg, hprev⟩ := ih (by omega)
      obtain ⟨H, hH, hcut⟩ := block _ _ hg 512 (by omega)
      rw [Nat.mul_succ, pow_succ]
      refine ⟨H, hH, ?_⟩
      rw [mul_assoc]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) hprev
  obtain ⟨G, hg, hresult⟩ := blocks (64 * m) le_rfl
  have hpos := pos _ (by omega) _ hg
  have small : 2 ^ (64 * m) ≤ (2 : ℕ) ^ (8 * m) :=
    (Nat.le_mul_of_pos_right _ hpos).trans (hresult.trans hc)
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 8 * m < 64 * m)).not_ge small

end DBF6
