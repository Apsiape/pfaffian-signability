import Pfaffian.Theorem1

/-!
# From a digraph to an `Instance`

An `Instance` lists the (one or two) out-arcs of each nonsink as a first head `h1` and an
optional second head `h2`.  This file shows that every digraph satisfying the degree
conditions of a normalized instance (`x, y` are sinks, every other vertex has
one or two out-neighbours) arises this way, with the same arc relation, so the theorems about
`Instance` apply to every such digraph (for any ordering of the two out-arcs).
-/

open Finset

namespace Pfaffian

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A digraph with four distinct terminals, `x, y` sinks and every other vertex of outdegree
one or two. -/
structure DegreeNormalDigraph (V : Type*) [DecidableEq V] [Fintype V] where
  arc : V → V → Prop
  [dec : DecidableRel arc]
  a : V
  b : V
  x : V
  y : V
  hab : a ≠ b
  hax : a ≠ x
  hay : a ≠ y
  hbx : b ≠ x
  hby : b ≠ y
  hxy : x ≠ y
  sink_x : ∀ w, ¬ arc x w
  sink_y : ∀ w, ¬ arc y w
  outdeg : ∀ u, u ≠ x → u ≠ y →
    1 ≤ (Finset.univ.filter (arc u)).card ∧ (Finset.univ.filter (arc u)).card ≤ 2

namespace DegreeNormalDigraph

variable (G : DegreeNormalDigraph V)

attribute [instance] DegreeNormalDigraph.dec

theorem exists_heads (u : V) (hx : u ≠ G.x) (hy : u ≠ G.y) :
    ∃ w₁ : V, ∃ w₂ : Option V, (∀ w, w₂ = some w → w ≠ w₁) ∧
      ∀ w, G.arc u w ↔ (w = w₁ ∨ w₂ = some w) := by
  obtain ⟨h1, h2⟩ := G.outdeg u hx hy
  have : (Finset.univ.filter (G.arc u)).card = 1 ∨ (Finset.univ.filter (G.arc u)).card = 2 := by
    omega
  rcases this with h | h
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h
    refine ⟨w, none, by simp, fun w' => ?_⟩
    have := congrArg (w' ∈ ·) hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
    simp [this]
  · obtain ⟨w₁, w₂, hne, hw⟩ := Finset.card_eq_two.1 h
    refine ⟨w₁, some w₂, fun w h => by cases h; exact hne.symm, fun w' => ?_⟩
    have := congrArg (w' ∈ ·) hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at this
    simp [this, eq_comm]

open Classical in
/-- The instance obtained by choosing an order of the out-arcs of each nonsink. -/
noncomputable def toInstance : Instance V where
  a := G.a
  b := G.b
  x := G.x
  y := G.y
  h1 u := if h : u ≠ G.x ∧ u ≠ G.y then (G.exists_heads u h.1 h.2).choose else u
  h2 u := if h : u ≠ G.x ∧ u ≠ G.y then (G.exists_heads u h.1 h.2).choose_spec.choose else none
  hab := G.hab
  hax := G.hax
  hay := G.hay
  hbx := G.hbx
  hby := G.hby
  hxy := G.hxy
  h2_ne u w h := by
    by_cases hu : u ≠ G.x ∧ u ≠ G.y
    · simp only [hu, ne_eq, not_false_eq_true, and_self, dite_true] at h ⊢
      exact (G.exists_heads u hu.1 hu.2).choose_spec.choose_spec.1 w h
    · simp only [hu, dite_false, reduceCtorEq] at h

/-- The instance has exactly the arcs of the digraph. -/
theorem adj_toInstance (u w : V) : G.toInstance.Adj u w ↔ G.arc u w := by
  by_cases hu : u ≠ G.x ∧ u ≠ G.y
  · have hspec := (G.exists_heads u hu.1 hu.2).choose_spec.choose_spec.2 w
    simp only [Instance.Adj, toInstance, hu, ne_eq, not_false_eq_true, and_self, dite_true,
      true_and]
    exact hspec.symm
  · constructor
    · rintro ⟨hx, hy, -⟩; exact absurd ⟨hx, hy⟩ hu
    · intro h
      exfalso
      by_cases hx : u = G.x
      · subst hx; exact G.sink_x w h
      · have hy : u = G.y := by by_contra hy; exact hu ⟨hx, hy⟩
        subst hy; exact G.sink_y w h

/-- Directed two-linkage in the digraph itself. -/
def IsPath (f : ℕ → V) (n : ℕ) (s t : V) : Prop :=
  f 0 = s ∧ f n = t ∧ (∀ i < n, G.arc (f i) (f (i + 1))) ∧ ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j

def HasLinkage : Prop :=
  ∃ f n g k, G.IsPath f n G.a G.x ∧ G.IsPath g k G.b G.y ∧ ∀ i ≤ n, ∀ j ≤ k, f i ≠ g j

theorem hasLinkage_toInstance : G.toInstance.HasLinkage ↔ G.HasLinkage := by
  simp only [Instance.HasLinkage, Instance.IsPath, HasLinkage, IsPath, adj_toInstance]
  rfl

/-- **Theorem 1 for a digraph**: the digraph has a directed two-linkage iff the
constructed pair is not Pfaffian, iff it is not signable. -/
theorem theorem1 {K : Type*} [Field K] [CharZero K] :
    (G.HasLinkage ↔ ¬ IsPfaffian (G.toInstance.A K) (G.toInstance.P K)) ∧
    (G.HasLinkage ↔ ¬ IsSignable (G.toInstance.A K) (G.toInstance.P K)) := by
  rw [← hasLinkage_toInstance]
  exact ⟨Instance.theorem1_pfaffian, Instance.theorem1_signable⟩

end DegreeNormalDigraph

end Pfaffian
