import Interval
import Geometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

namespace DBF6

open Finset
open scoped Classical

abbrev Request (n : ℕ) := Finset (Vertex n) × Finset (Vertex n)

variable {n : ℕ}

def hit (r : Request n) (e : Vertex n × Vertex n) : Prop :=
  e.1 ∈ r.1 ∧ e.2 ∈ r.2

noncomputable def pending (G : SimpleGraph (Vertex n)) : Finset (Request n) :=
  univ.filter fun r => n ≤ r.1.card ∧ n ≤ r.2.card ∧
    ∀ x ∈ r.1, ∀ y ∈ r.2, x.1 ≠ y.1 ∧ ¬ G.Adj x y

theorem pending_bound (G : SimpleGraph (Vertex n)) :
    (pending G).card ≤ 2^(8*(4*n)) := by
  refine (card_filter_le _ _).trans ?_
  simp only [card_univ, Request, Fintype.card_prod, Fintype.card_finset,
    Vertex, Part, Fintype.card_fin, ← pow_add]
  exact le_of_eq (congrArg (fun i : ℕ => 2^i) (by omega))

theorem done_dense {G : SimpleGraph (Vertex n)} (hc : (pending G).card = 0) :
    DensePairs G := by
  intro i j hij A B ha hb
  by_contra! none
  let f (p : Fin 4) := fun v : Part n => (p,v)
  have inj (p : Fin 4) : Function.Injective (f p) := fun _ _ h => congrArg Prod.snd h
  have mem : (A.image (f i), B.image (f j)) ∈ pending G := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_, ?_⟩
    · simpa only [card_image_of_injective _ (inj i)] using ha
    · simpa only [card_image_of_injective _ (inj j)] using hb
    · intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact ⟨hij,none u hu v hv⟩
  exact (card_pos.mpr ⟨_,mem⟩).ne' hc

noncomputable def legal (G : SimpleGraph (Vertex n)) (g D : ℕ) :
    Finset (Vertex n × Vertex n) :=
  univ.filter fun e => e.1.1 ≠ e.2.1 ∧ deg G e.1 < D ∧ deg G e.2 < D ∧
    e.2 ∉ near G g e.1

theorem legal_bound (G : SimpleGraph (Vertex n)) (g D : ℕ) :
    (legal G g D).card ≤ 16*(4*n)*(4*n) := by
  refine (card_filter_le _ _).trans ?_
  simp only [card_univ, Vertex, Part, Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

theorem legal_hits {G : SimpleGraph (Vertex n)} {D g : ℕ}
    (hdeg : ∀ v, deg G v ≤ D)
    (hsize : 16*(D+1)^g ≤ n)
    (hsat : 16*(univ.filter fun v => D ≤ deg G v).card ≤ n)
    (r : Request n) (hr : r ∈ pending G) :
    (4*n)*(4*n) ≤ 32*((legal G g D).filter (hit r)).card := by
  let sat := univ.filter fun v => D ≤ deg G v
  let U := r.1 \ sat
  let V (x : Vertex n) := r.2 \ (sat ∪ near G g x)
  let E := (legal G g D).filter (hit r)
  obtain ⟨ha,hb,cross⟩ := (mem_filter.mp hr).2
  have left : 4*U.card ≥ 3*n := by
    have h := card_le_card_sdiff_add_card (s := r.1) (t := sat)
    change 16 * sat.card ≤ n at hsat
    unfold U
    omega
  have right (x : Vertex n) : 4*(V x).card ≥ 3*n := by
    have h := card_le_card_sdiff_add_card (s := r.2) (t := sat ∪ near G g x)
    have h' := card_union_le sat (near G g x)
    have h'' := near_bound hdeg g x
    change 16 * sat.card ≤ n at hsat
    unfold V
    omega
  have fiber (x : Vertex n) (hx : x ∈ U) :
      3*n ≤ 4*(E.filter fun e => e.1 = x).card := by
    obtain ⟨ha',hxa⟩ := mem_sdiff.mp hx
    refine (right x).trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun y => (x,y))
    · intro y hy
      obtain ⟨hyb,hn⟩ := mem_sdiff.mp hy
      have hy' := mt (fun h => mem_union_left (near G g x) h) hn
      have hxD : deg G x < D := lt_of_not_ge (fun h => hxa (mem_filter.mpr ⟨mem_univ _,h⟩))
      have hyD : deg G y < D := lt_of_not_ge (fun h => hy' (mem_filter.mpr ⟨mem_univ _,h⟩))
      have far : y ∉ near G g x := fun h => hn (mem_union_right _ h)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (cross x ha' y hyb).1, hxD,hyD,far⟩,ha',hyb⟩,rfl⟩
    · intro y _ z _ e
      exact congrArg Prod.snd e
  have prod : U.card * (3*n) ≤ 4 * E.card := by
    have hsum := sum_le_sum fiber
    rw [sum_const, smul_eq_mul, ← mul_sum, sum_card_fiberwise_eq_card_filter E U Prod.fst]
      at hsum
    exact hsum.trans (Nat.mul_le_mul_left _ (card_filter_le _ _))
  have p := Nat.mul_le_mul_right (3*n) left
  rw [Nat.mul_assoc 4] at p
  have sq := p.trans (Nat.mul_le_mul_left 4 prod)
  change (4*n)*(4*n) ≤ 32*E.card
  rw [show (4*n)*(4*n) = 16*(n*n) by ring]
  rw [show 3*n*(3*n)=9*(n*n) by ring] at sq
  omega

theorem remaining {G : SimpleGraph (Vertex n)} (x y : Vertex n) (hxy : x.1 ≠ y.1) :
    pending (add G x y) ⊆ (pending G).filter (fun r => ¬ hit r (x,y)) := by
  intro r hr
  obtain ⟨ha,hb,h⟩ := (mem_filter.mp hr).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha,hb,?_⟩,?_⟩
  · intro u hu v hv
    exact ⟨(h u hu v hv).1, fun e =>
      (h u hu v hv).2 ((add_adj _ _ _ _ _).mpr (Or.inl e))⟩
  · rintro ⟨hx,hy⟩
    exact (h x hx y hy).2 ((add_adj _ _ _ _ _).mpr
      (Or.inr ⟨Or.inl ⟨rfl,rfl⟩, fun e => hxy (congrArg Prod.fst e)⟩))

end DBF6
