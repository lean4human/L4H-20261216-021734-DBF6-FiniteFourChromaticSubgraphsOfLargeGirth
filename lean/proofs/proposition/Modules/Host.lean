import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace DBF6

structure Arc (X : Type) [LinearOrder X] where
  left : X
  right : X
  ordered : left < right

variable {X A : Type} [LinearOrder X]

/-- The product of the shift graph with a complete graph on the labels. -/
def host (X A : Type) [LinearOrder X] : SimpleGraph (Arc X × A) where
  Adj u v := u.2 ≠ v.2 ∧ (u.1.right = v.1.left ∨ v.1.right = u.1.left)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every countable coloring of the product gives an injection from the
ordered ground set into the set of families of color vectors. -/
theorem inject_vectors (ha : ¬ Countable A) (c : (host X A).Coloring ℕ) :
    ∃ f : X → Set (A → ℕ), Function.Injective f := by
  let v : Arc X → A → ℕ := fun e a => c (e, a)
  have distinct (d e : Arc X) (h : d.right = e.left) : v d ≠ v e := by
    intro heq
    apply ha
    refine ⟨v d, ?_⟩
    intro a b hab
    by_contra hne
    apply c.valid (v := (d, a)) (w := (e, b)) ⟨hne, Or.inl h⟩
    exact hab.trans (congrFun heq b)
  let f : X → Set (A → ℕ) := fun x => {s | ∃ e, e.right = x ∧ v e = s}
  have sep (x y : X) (h : x < y) : f x ≠ f y := by
    let e : Arc X := ⟨x, y, h⟩
    intro hxy
    have hm : v e ∈ f y := ⟨e, rfl, rfl⟩
    rw [← hxy] at hm
    obtain ⟨d, hd, hdv⟩ := hm
    exact distinct d e hd hdv
  refine ⟨f, ?_⟩
  intro x y h
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact (sep x y hxy h).elim
  · exact hxy
  · exact (sep y x hyx h.symm).elim

end DBF6
