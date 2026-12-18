import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DBF6

open Finset SimpleGraph

variable {V : Type} {G : SimpleGraph V} {x y : V} {g D : ℕ}

def add (G : SimpleGraph V) (x y : V) : SimpleGraph V := G ⊔ edge x y

theorem add_adj (G : SimpleGraph V) (x y u v : V) :
    (add G x y).Adj u v ↔ G.Adj u v ∨ ((u = x ∧ v = y ∨ u = y ∧ v = x) ∧ u ≠ v) := by
  rw [add, sup_adj, edge_adj]

variable [Fintype V]

open scoped Classical in
noncomputable def neighbors (G : SimpleGraph V) (v : V) :=
  univ.filter (fun w => G.Adj v w)

theorem mem_neighbors {v w : V} :
    w ∈ neighbors G v ↔ G.Adj v w := by simp [neighbors]

noncomputable def deg (G : SimpleGraph V) (v : V) : ℕ := (neighbors G v).card

theorem deg_bot (v : V) : deg (⊥ : SimpleGraph V) v = 0 := by
  classical
  simp [deg, neighbors]

theorem sat_bound (G : SimpleGraph V) (D : ℕ) :
    (univ.filter (fun v => D ≤ deg G v)).card * D ≤ ∑ v, deg G v := by
  let S := univ.filter (fun v => D ≤ deg G v)
  calc
    _ = ∑ _ ∈ S, D := by simp [S]
    _ ≤ ∑ v ∈ S, deg G v :=
      sum_le_sum (fun _ h => (mem_filter.mp h).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; exact Nat.zero_le _)

open scoped Classical in
theorem add_deg_step (G : SimpleGraph V) (x y v : V) :
    deg (add G x y) v ≤ deg G v + (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  let T : Finset V := if v = x then {y} else ∅
  let U : Finset V := if v = y then {x} else ∅
  have hs : neighbors (add G x y) v ⊆ neighbors G v ∪ T ∪ U := by
    intro w hw
    rw [mem_neighbors, add_adj] at hw
    rcases hw with h | ⟨(⟨h, rfl⟩ | ⟨h, rfl⟩), _⟩
    · exact mem_union_left _ (mem_union_left _ (mem_neighbors.mpr h))
    · exact mem_union_left _ (mem_union_right _ (by simp [T, h]))
    · exact mem_union_right _ (by simp [U, h])
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have ht : T.card = if v = x then 1 else 0 := by unfold T; split <;> simp
  have hu : U.card = if v = y then 1 else 0 := by unfold U; split <;> simp
  rw [hu, ← ht]
  exact Nat.add_le_add_right (card_union_le _ _) _

theorem add_deg (h : ∀ v, deg G v ≤ D) (hx : deg G x < D) (hy : deg G y < D)
    (v : V) : deg (add G x y) v ≤ D := by
  classical
  by_cases he : x = y
  · subst y
    have eq : add G x x = G := by
      ext a b
      rw [add_adj]
      exact or_iff_left (fun ⟨hor, hn⟩ => hn (by rcases hor with ⟨e,f⟩ | ⟨e,f⟩ <;> exact e.trans f.symm))
    rw [eq]
    exact h v
  refine (add_deg_step G x y v).trans ?_
  split_ifs with h₁ h₂ h₂
  · exact (he (h₁.symm.trans h₂)).elim
  · simpa [h₁] using hx
  · simpa [h₂] using hy
  · simpa using h v

theorem add_sum (G : SimpleGraph V) (x y : V) :
    (∑ v, deg (add G x y) v) ≤ (∑ v, deg G v) + 2 := by
  classical
  refine (sum_le_sum (s := univ) (fun v _ => add_deg_step G x y v)).trans ?_
  simp [sum_add_distrib, Nat.add_assoc]

open scoped Classical in
noncomputable def near (G : SimpleGraph V) (g : ℕ) (v : V) : Finset V :=
  univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ g)

theorem mem_near {v w : V} :
    w ∈ near G g v ↔ ∃ p : G.Walk v w, p.length ≤ g := by simp [near]

theorem near_bound (h : ∀ v, deg G v ≤ D) (g : ℕ) (x : V) :
    (near G g x).card ≤ (D + 1)^g := by
  classical
  induction g generalizing x with
  | zero =>
    have hs : near G 0 x ⊆ {x} := by
      intro y hy
      obtain ⟨p, hp⟩ := mem_near.mp hy
      cases p with
      | nil => exact mem_singleton_self _
      | cons _ _ => simp at hp
    simpa using card_le_card hs
  | succ g ih =>
    let S := insert x (neighbors G x)
    have hS : S.card ≤ D+1 := (card_insert_le _ _).trans (Nat.add_le_add_right (h x) 1)
    have hs : near G (g+1) x ⊆ S.biUnion (near G g) := by
      intro y hy
      obtain ⟨p, hp⟩ := mem_near.mp hy
      apply mem_biUnion.mpr
      cases p with
      | nil => exact ⟨x, mem_insert_self _ _, mem_near.mpr ⟨.nil, Nat.zero_le _⟩⟩
      | @cons _ v _ hv p =>
        exact ⟨v, mem_insert_of_mem (mem_neighbors.mpr hv),
          mem_near.mpr ⟨p, Nat.le_of_succ_le_succ hp⟩⟩
    calc
      _ ≤ _ := card_le_card hs
      _ ≤ ∑ v ∈ S, (near G g v).card := card_biUnion_le
      _ ≤ ∑ _ ∈ S, (D + 1)^g := sum_le_sum (fun v _ => ih v)
      _ = S.card * (D + 1)^g := by simp
      _ ≤ (D + 1)^(g + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hS

omit [Fintype V] in
theorem bot_cycle (g : ℕ) (v : V) (w : (⊥ : SimpleGraph V).Walk v v) :
    w.IsCycle → g ≤ w.length := by
  cases w with
  | nil => exact fun h => (h.ne_nil rfl).elim
  | cons h _ => exact False.elim h

omit [Fintype V] in
theorem old_edges {u v : V} (p : (add G x y).Walk u v)
    (hn : s(x, y) ∉ p.edges) : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
  rintro ⟨a, b⟩ he
  have ha := p.adj_of_mem_edges he
  rcases ha with h | h
  · exact h
  · exact (hn (((adj_edge x y).mp h).1.symm ▸ he)).elim

omit [Fintype V] in
theorem split_trail {u v : V} (p : (add G x y).Walk u v) (ht : p.IsTrail)
    (he : s(x, y) ∈ p.edges) :
    (∃ (a : G.Walk u x) (b : G.Walk y v), a.length + b.length + 1 = p.length) ∨
    (∃ (a : G.Walk u y) (b : G.Walk x v), a.length + b.length + 1 = p.length) := by
  induction p with
  | nil => simp at he
  | @cons u z v h p ih =>
    obtain ⟨ht', hn⟩ := (Walk.isTrail_cons h p).mp ht
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with eq | he
    · have hh : s(x, y) ∉ p.edges := eq.symm ▸ hn
      rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨.nil, p.transfer G (old_edges p hh), by simp⟩
      · exact .inr ⟨.nil, p.transfer G (old_edges p hh), by simp⟩
    · have hu : G.Adj u z := by
        rcases h with h' | h'
        · exact h'
        · exact (hn (((adj_edge x y).mp h').1 ▸ he)).elim
      rcases ih ht' he with ⟨a, b, hl⟩ | ⟨a, b, hl⟩
      · exact .inl ⟨.cons hu a, b, by simp only [Walk.length_cons]; omega⟩
      · exact .inr ⟨.cons hu a, b, by simp only [Walk.length_cons]; omega⟩

theorem add_cycle (hc : ∀ v (w : G.Walk v v), w.IsCycle → g ≤ w.length)
    (hf : y ∉ near G g x) :
    ∀ v (w : (add G x y).Walk v v), w.IsCycle → g ≤ w.length := by
  intro v w hw
  by_cases he : s(x, y) ∈ w.edges
  · by_contra! hlt
    apply hf
    apply mem_near.mpr
    rcases split_trail w hw.isTrail he with ⟨a, b, hl⟩ | ⟨a, b, hl⟩
    · exact ⟨(b.append a).reverse, by rw [Walk.length_reverse, Walk.length_append]; omega⟩
    · exact ⟨b.append a, by rw [Walk.length_append]; omega⟩
  · have h := hc v (w.transfer G (old_edges w he)) ((Walk.isCycle_transfer _).mpr hw)
    simpa only [Walk.length_transfer] using h

end DBF6
