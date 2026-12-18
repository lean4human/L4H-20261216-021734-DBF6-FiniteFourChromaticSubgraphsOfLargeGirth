import Target
import Host
import Supply

open DBF6 Cardinal

theorem DBF6.of_finite
    (h : ∀ g : ℕ, ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
      H.chromaticNumber = 4 ∧ g ≤ H.girth ∧
      ∀ (Y : Type) [LinearOrder Y] (a b : W → Y), (∀ w, a w < b w) →
        (∀ u v, H.Adj u v → b u = a v ∨ b v = a u) → False) :
    ¬ wishpool_target_prop := by
  classical
  let L := (ℵ_ 1 : Cardinal.{0}).out
  have hL : ¬ Countable L := by
    intro hc
    have hcard := Cardinal.mk_le_aleph0_iff.mpr hc
    change Cardinal.mk ((ℵ_ 1 : Cardinal.{0}).out) ≤ ℵ₀ at hcard
    rw [Cardinal.mk_out] at hcard
    exact aleph0_lt_aleph_one.not_ge hcard
  let Y := Set (Set (L → ℕ))
  let : LinearOrder Y := linearOrderOfSTO WellOrderingRel
  have wide : Nonempty ((host Y L).Coloring L) :=
    ⟨SimpleGraph.Coloring.mk Prod.snd (fun hadj => hadj.1)⟩
  have narrow : ¬ Nonempty ((host Y L).Coloring ℕ) := by
    rintro ⟨c⟩
    obtain ⟨f, hf⟩ := inject_vectors hL c
    exact Function.cantor_injective f hf
  intro conjecture
  obtain ⟨g, hg⟩ := conjecture _ (host Y L) ⟨wide, narrow⟩
  obtain ⟨W, hw, H, hχ, hgr, hbad⟩ := h g
  obtain ⟨e⟩ := @hg W hw H hχ hgr
  exact hbad Y (fun w => (e.toHom w).1.left) (fun w => (e.toHom w).1.right)
    (fun w => (e.toHom w).1.ordered) (fun _ _ h' => (e.toHom.map_rel' h').2)

theorem DBF6.of_dense_girth
    (supply : ∀ g : ℕ, ∃ (n : ℕ) (H : SimpleGraph (Vertex n)),
      0 < n ∧ g ≤ H.girth ∧ (∀ u v, H.Adj u v → u.1 ≠ v.1) ∧ DensePairs H) :
    ¬ wishpool_target_prop := by
  apply of_finite
  intro g
  obtain ⟨n, H, hn, hg, hp, hd⟩ := supply g
  exact ⟨_, inferInstance, H, chromatic_four hd hp, hg, fun _ _ a b => no_intervals hn hd a b⟩

theorem DBF6.of_dense_cycles
    (supply : ∀ g : ℕ, ∃ (n : ℕ) (H : SimpleGraph (Vertex n)),
      0 < n ∧ (∀ u v, H.Adj u v → u.1 ≠ v.1) ∧ DensePairs H ∧
      ∀ v (w : H.Walk v v), w.IsCycle → g ≤ w.length) :
    ¬ wishpool_target_prop := by
  apply of_dense_girth
  intro g
  obtain ⟨n, H, hn, hp, hd, hc⟩ := supply g
  have cy : ¬ H.IsAcyclic := by
    intro hf
    have h := hf.chromaticNumber_le_two
    rw [chromatic_four hd hp] at h
    norm_num at h
  obtain ⟨v, w, hw, heq⟩ := SimpleGraph.exists_girth_eq_length.mpr cy
  exact ⟨n, H, hn, heq.symm ▸ hc v w hw, hp, hd⟩

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  DBF6.of_dense_cycles DBF6.supply
