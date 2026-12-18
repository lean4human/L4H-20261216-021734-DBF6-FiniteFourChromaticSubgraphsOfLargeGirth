import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max

namespace DBF6

open Finset

abbrev Part (n : ℕ) := Fin (4 * n)
abbrev Vertex (n : ℕ) := Fin 4 × Part n

variable {n : ℕ} {H : SimpleGraph (Vertex n)}

/-- No pair of big subsets on different sides is anticomplete. -/
def DensePairs (G : SimpleGraph (Vertex n)) : Prop :=
  ∀ i j : Fin 4, i ≠ j → ∀ A B : Finset (Part n), n ≤ A.card → n ≤ B.card →
    ∃ x ∈ A, ∃ y ∈ B, G.Adj (i, x) (j, y)

theorem chromatic_four (hd : DensePairs H)
    (hpart : ∀ u v, H.Adj u v → u.1 ≠ v.1) :
    H.chromaticNumber = 4 := by
  have ht : H.chromaticNumber = (↑(3 : ℕ) : ℕ∞) + 1 := by
    apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    refine ⟨⟨SimpleGraph.Coloring.mk Prod.fst (fun h => hpart _ _ h)⟩, ?_⟩
    rintro ⟨c⟩
    have large (i : Fin 4) := Fintype.exists_le_card_fiber_of_mul_le_card
      (fun x : Part n => c (i, x)) (n := n)
      (by simp only [Fintype.card_fin, Part]; omega)
    choose d hd' using large
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt d
      (by simp)
    obtain ⟨x, hx, y, hy, hadj⟩ := hd i j hij _ _ (hd' i) (hd' j)
    exact c.valid hadj (((mem_filter.mp hx).2.trans heq).trans (mem_filter.mp hy).2.symm)
  rw [← Nat.cast_add_one] at ht
  exact ht

variable {Y : Type} [LinearOrder Y]

theorem threshold (hn : 0 < n) (b : Vertex n → Y) :
    ∃ (p : Fin 4) (A : Finset (Part n)) (z : Y), n ≤ A.card ∧
      (∀ x ∈ A, b (p, x) ≤ z) ∧
      ∀ i : Fin 4, ∀ B : Finset (Part n), n ≤ B.card → ∃ y ∈ B, z ≤ b (i, y) := by
  classical
  let T := {t : Fin 4 × Finset (Part n) // n ≤ t.2.card}
  have big (t : T) : t.val.2.Nonempty := card_pos.mp (hn.trans_le t.property)
  choose u hu hu' using fun t : T =>
    exists_max_image t.val.2 (fun x => b (t.val.1, x)) (big t)
  let s : T := ⟨(0, univ), by simp only [card_univ, Part, Fintype.card_fin]; omega⟩
  obtain ⟨t, _, ht⟩ := exists_min_image univ (fun v : T => b (v.val.1, u v))
    ⟨s, mem_univ _⟩
  refine ⟨t.val.1, t.val.2, b (t.val.1, u t), t.property, hu' t, ?_⟩
  intro i B hB
  let v : T := ⟨(i, B), hB⟩
  exact ⟨u v, hu v, ht v (mem_univ v)⟩

theorem no_intervals (hn : 0 < n) (hd : DensePairs H)
    (a b : Vertex n → Y) (hab : ∀ w, a w < b w)
    (he : ∀ u v, H.Adj u v → b u = a v ∨ b v = a u) : False := by
  classical
  obtain ⟨p, A, z, hA, hbound, hcut⟩ := threshold hn b
  let c : Vertex n → Fin 4 := fun w =>
    if b w < z then 0 else if z < a w then 1 else if b w = z then 2 else 3
  let I := (univ : Finset (Fin 4)).erase p
  have large (i : I) := Fintype.exists_le_card_fiber_of_mul_le_card
    (fun x : Part n => c (i.val, x)) (n := n)
    (by simp [Part])
  choose d hd' using large
  have nonzero (i : I) : d i ≠ 0 := by
    intro hi
    obtain ⟨y, hy, hz⟩ := hcut i.val _ (hd' i)
    have h := (mem_filter.mp hy).2.trans hi
    simp [c, not_lt.mpr hz] at h
    split_ifs at h <;> contradiction
  have not_one (i : I) : d i ≠ 1 := by
    intro hi
    obtain ⟨x, hx, y, hy, hadj⟩ := hd p i.val (ne_of_mem_erase i.property).symm
      A _ hA (hd' i)
    have h := (mem_filter.mp hy).2.trans hi
    have hz : z < a (i.val, y) := by
      unfold c at h
      split_ifs at h <;> first | assumption | contradiction
    have hlt := (hbound x hx).trans_lt hz
    rcases he _ _ hadj with eq | eq
    · exact hlt.ne eq
    · exact (((hab _).trans hlt).trans (hab _)).ne' eq
  let d' : I → Bool := fun i => decide (d i = 2)
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt d'
    (by simp [I])
  have hij : d i = d j := by
    simp only [d', decide_eq_decide] at heq
    have := nonzero i
    have := not_one i
    have := nonzero j
    have := not_one j
    omega
  obtain ⟨x, hx, y, hy, hadj⟩ := hd i.val j.val (fun h => hne (Subtype.ext h))
    _ _ (hd' i) (hd' j)
  have same : c (i.val, x) = c (j.val, y) :=
    ((mem_filter.mp hx).2.trans hij).trans (mem_filter.mp hy).2.symm
  have h₀ : c (i.val, x) ≠ 0 := (mem_filter.mp hx).2 ▸ nonzero i
  have h₁ : c (i.val, x) ≠ 1 := (mem_filter.mp hx).2 ▸ not_one i
  have no_touch (s t : Vertex n) (hst : c s = c t)
      (hs₀ : c s ≠ 0) (hs₁ : c s ≠ 1) : b s ≠ a t := by
    intro h
    have hleft : z ≤ b s := le_of_not_gt fun h' => hs₀ (by simp [c, h'])
    have hright : a t ≤ z := by
      by_contra! ht
      exact hs₁ (hst.trans (by simp [c, ht, (ht.trans (hab t)).not_gt]))
    have hb : b s = z := le_antisymm (h.trans_le hright) hleft
    have hat : a t = z := h.symm.trans hb
    have hbt : z < b t := hat ▸ hab t
    have has' : a s < z := hb ▸ hab s
    simp [c, hb, hat, hbt.not_gt, hbt.ne', has'.not_gt] at hst
  rcases he _ _ hadj with eq | eq
  · exact no_touch _ _ same h₀ h₁ eq
  · exact no_touch _ _ same.symm (same ▸ h₀) (same ▸ h₁) eq

end DBF6
