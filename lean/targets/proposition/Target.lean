import Mathlib

open Cardinal

def wishpool_target_prop : Prop :=
  ∀ (V : Type) (G : SimpleGraph V),
    (Nonempty (G.Coloring ((ℵ_ 1 : Cardinal.{0}).out)) ∧
      ¬ Nonempty (G.Coloring ℕ)) →
    ∃ g : ℕ, ∀ (W : Type) [Finite W] (H : SimpleGraph W),
      H.chromaticNumber = 4 → g ≤ H.girth → SimpleGraph.IsContained H G
