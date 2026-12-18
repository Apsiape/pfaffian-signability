import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Set.Defs

/-!
# Directed two-linkage instances (Section 3)

An instance is a digraph `D` with four distinct terminals `a, b, x, y`; the question is whether
there are vertex-disjoint directed paths `a → x` and `b → y`.

We work with *normalized* instances in the sense of Section 3: `x, y` are sinks, every
other vertex ("nonsink") has one or two outgoing arcs, and there are no duplicate arcs.  We
record the out-arcs of a nonsink `u` as a first head `h1 u` and an optional second head
`h2 u ≠ some (h1 u)`.  The values of `h1, h2` at `x, y` are ignored.  The order of the two
out-arcs is part of the data: every theorem holds for every choice of this order, as the
paper's construction requires.

The remaining normalization properties of Section 3 (no loops, no arcs entering `a, b`,
reachability) are not needed for Theorem 1 and are stated separately where they are used.
-/

namespace Pfaffian

/-- A normalized directed two-linkage instance. -/
structure Instance (V : Type*) where
  a : V
  b : V
  x : V
  y : V
  /-- The first out-neighbour of a nonsink. -/
  h1 : V → V
  /-- The second out-neighbour of a nonsink, if it has outdegree two. -/
  h2 : V → Option V
  hab : a ≠ b
  hax : a ≠ x
  hay : a ≠ y
  hbx : b ≠ x
  hby : b ≠ y
  hxy : x ≠ y
  /-- No duplicate arcs. -/
  h2_ne : ∀ u w, h2 u = some w → w ≠ h1 u

variable {V : Type*} (I : Instance V)

namespace Instance

/-- The arcs of `D`: `u → w` for a nonsink `u` and `w` one of its (one or two) heads. -/
def Adj (u w : V) : Prop :=
  u ≠ I.x ∧ u ≠ I.y ∧ (w = I.h1 u ∨ I.h2 u = some w)

instance [DecidableEq V] : DecidableRel I.Adj := fun u w => by
  unfold Adj; infer_instance

/-- The arc set of `D`, indexing the subdivision vertices `t_e`. -/
def Arc : Type _ := {e : V × V // I.Adj e.1 e.2}

instance [DecidableEq V] : DecidableEq I.Arc := by unfold Arc; infer_instance

instance [DecidableEq V] [Fintype V] : Fintype I.Arc := by unfold Arc; infer_instance

/-- The arc `u → w` of `D`. -/
def mkArc (u w : V) (h : I.Adj u w) : I.Arc := ⟨(u, w), h⟩

/-- The first out-arc of a nonsink. -/
def arc1 (u : V) (hx : u ≠ I.x) (hy : u ≠ I.y) : I.Arc := I.mkArc u (I.h1 u) ⟨hx, hy, Or.inl rfl⟩

/-- The second out-arc of a nonsink of outdegree two. -/
def arc2 (u w : V) (hx : u ≠ I.x) (hy : u ≠ I.y) (h : I.h2 u = some w) : I.Arc :=
  I.mkArc u w ⟨hx, hy, Or.inr h⟩

/-- A directed path `f 0 = s, f 1, ..., f n = t` in `D` with distinct vertices. -/
def IsPath (f : ℕ → V) (n : ℕ) (s t : V) : Prop :=
  f 0 = s ∧ f n = t ∧ (∀ i < n, I.Adj (f i) (f (i + 1))) ∧
    ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j

/-- The instance has a directed two-linkage: vertex-disjoint directed paths `a → x` and
`b → y`. -/
def HasLinkage : Prop :=
  ∃ f n g k, I.IsPath f n I.a I.x ∧ I.IsPath g k I.b I.y ∧ ∀ i ≤ n, ∀ j ≤ k, f i ≠ g j

/-- No loops; needed only for the unit diagonal in Section 5. -/
def Loopless : Prop := ∀ u, ¬ I.Adj u u

end Instance

end Pfaffian
