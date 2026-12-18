import Requests
import Greedy

namespace DBF6

open Finset
open scoped Classical

variable {n g D : ℕ}

def Valid (n g D k : ℕ) (G : SimpleGraph (Vertex n)) : Prop :=
  (∀ x, deg G x ≤ D) ∧ (∑ x, deg G x) ≤ 2*k ∧
  (∀ x y, G.Adj x y → x.1 ≠ y.1) ∧
  ∀ x (w : G.Walk x x), w.IsCycle → g ≤ w.length

theorem valid_start (n g D : ℕ) : Valid n g D 0 ⊥ := by
  refine ⟨fun x => by simp [deg_bot], by simp [deg_bot], ?_, bot_cycle g⟩
  exact fun _ _ h => False.elim h

theorem valid_step {k : ℕ} {G : SimpleGraph (Vertex n)}
    (hG : Valid n g D k G) {x y : Vertex n} (h : (x,y) ∈ legal G g D) :
    Valid n g D (k+1) (add G x y) := by
  obtain ⟨hd, hs, hp, hc⟩ := hG
  obtain ⟨hne,hx,hy,far⟩ := (mem_filter.mp h).2
  refine ⟨add_deg hd hx hy, (add_sum G x y).trans (by omega), ?_, add_cycle hc far⟩
  intro a b hab
  rcases (add_adj G x y a b).mp hab with h | ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),_⟩
  · exact hp a b h
  · exact hne
  · exact Ne.symm hne

theorem progress (hn : 0 < n) (hsize : 16*(D+1)^g ≤ n) (hD : D = 4194304)
    (k : ℕ) (hk : k < 32768*(4*n)) (G : SimpleGraph (Vertex n))
    (hG : Valid n g D k G) (nonempty : 0 < (pending G).card) :
    ∃ H, Valid n g D (k+1) H ∧ 512*(pending H).card ≤ 511*(pending G).card := by
  have sat : 16*(univ.filter fun v => D ≤ deg G v).card ≤ n := by
    have bound := (sat_bound G D).trans hG.2.1
    rw [hD] at bound ⊢
    omega
  obtain ⟨⟨x,y⟩,he,hits⟩ := many_hits (pending G) (legal G g D) hit (4*n)
    (by omega) nonempty (legal_bound G g D) (legal_hits hG.1 hsize sat)
  refine ⟨add G x y, valid_step hG he, ?_⟩
  have hxy : x.1 ≠ y.1 := (mem_filter.mp he).2.1
  have rest := card_le_card (remaining (G := G) x y hxy)
  have split := card_filter_add_card_filter_not (s := pending G) (fun r => hit r (x,y))
  omega

theorem supply (g : ℕ) : ∃ (n : ℕ) (H : SimpleGraph (Vertex n)),
    0 < n ∧ (∀ u v, H.Adj u v → u.1 ≠ v.1) ∧ DensePairs H ∧
    ∀ v (w : H.Walk v v), w.IsCycle → g ≤ w.length := by
  let D : ℕ := 4194304
  let n := 16*(D+1)^g
  have hn : 0 < n := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))
  obtain ⟨k,_,H,hH,done⟩ := greedy (4*n) (by omega) (Valid n g D)
    (fun G => (pending G).card) ⊥ (valid_start n g D) (pending_bound _)
    (progress hn le_rfl rfl)
  exact ⟨n,H,hn,hH.2.2.1,done_dense done,hH.2.2.2⟩

end DBF6
