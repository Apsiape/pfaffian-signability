import Pfaffian.Construction
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Following the selected arcs (Section 4)

For a selection `χ`, every ordinary vertex has exactly one selected outgoing arc, `z` has two
(the special colors) and `x, y` none.  `walk χ o k` follows the selected arcs for `k` steps,
stopping at `z` (`none`) and at the sinks.  The two *branches* start with the special arcs.

We derive the kernel vectors used in the proof of Lemma 4: a closed walk of ordinary
vertices, a branch returning to `z`, or two branches ending at the same sink each give a
nonzero vector in the kernel of the selected incidence matrix.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] (I : Instance V)

/-- An ordinary position: a vertex other than `z, x, y`. -/
def IsOrd : Option I.Node → Prop
  | none => False
  | some n => ¬ I.IsSink n

instance : DecidablePred I.IsOrd := fun o => by
  cases o <;> unfold IsOrd <;> infer_instance

/-- One step along the selected arcs; `z` and the sinks are fixed. -/
def step (χ : I.Node → Bool) : Option I.Node → Option I.Node
  | none => none
  | some n => if I.IsSink n then some n else I.next χ n

/-- `k` steps along the selected arcs from `o`. -/
def walk (χ : I.Node → Bool) (o : Option I.Node) (k : ℕ) : Option I.Node := (I.step χ)^[k] o

/-- The branch started by the selected arc of a (special) color `κ`. -/
def branch (χ : I.Node → Bool) (κ : I.Node) (k : ℕ) : Option I.Node :=
  I.walk χ (I.next χ κ) k

/-- The branch of color `κ` reaches the original vertex `s` (a sink). -/
def Reaches (χ : I.Node → Bool) (κ : I.Node) (s : V) : Prop :=
  ∃ k, I.branch χ κ k = some (.v s)

variable {I}

theorem isSink_vx : I.IsSink (.v I.x) := Or.inl rfl
theorem isSink_vy : I.IsSink (.v I.y) := Or.inr rfl

theorem isOrd_some {n : I.Node} : I.IsOrd (some n) ↔ ¬ I.IsSink n := Iff.rfl

theorem not_isOrd_none : ¬ I.IsOrd none := id

theorem tail_of_not_sink {n : I.Node} (h : ¬ I.IsSink n) : I.tail n = some n := by
  cases n with
  | v u =>
    simp only [IsSink, Node.v.injEq] at h
    simp [tail, h]
  | _ => rfl

theorem tail_of_sink {n : I.Node} (h : I.IsSink n) : I.tail n = none := by
  rcases h with rfl | rfl <;> simp [tail]

theorem next_ne_self (χ : I.Node → Bool) {n : I.Node} (h : ¬ I.IsSink n) :
    I.next χ n ≠ some n := by
  have := I.tail_ne_head n (χ n)
  rw [tail_of_not_sink h] at this
  exact fun h' => this h'.symm

theorem step_none (χ : I.Node → Bool) : I.step χ none = none := rfl

theorem step_sink (χ : I.Node → Bool) {n : I.Node} (h : I.IsSink n) :
    I.step χ (some n) = some n := by simp [step, h]

theorem step_ord (χ : I.Node → Bool) {n : I.Node} (h : ¬ I.IsSink n) :
    I.step χ (some n) = I.next χ n := by simp [step, h]

theorem walk_zero (χ : I.Node → Bool) (o : Option I.Node) : I.walk χ o 0 = o := rfl

theorem walk_succ (χ : I.Node → Bool) (o : Option I.Node) (k : ℕ) :
    I.walk χ o (k + 1) = I.step χ (I.walk χ o k) :=
  Function.iterate_succ_apply' _ _ _

theorem walk_succ' (χ : I.Node → Bool) (o : Option I.Node) (k : ℕ) :
    I.walk χ o (k + 1) = I.walk χ (I.step χ o) k :=
  Function.iterate_succ_apply _ _ _

theorem walk_add (χ : I.Node → Bool) (o : Option I.Node) (j k : ℕ) :
    I.walk χ o (j + k) = I.walk χ (I.walk χ o j) k := by
  unfold walk
  rw [add_comm, Function.iterate_add_apply]

theorem walk_none (χ : I.Node → Bool) (k : ℕ) : I.walk χ none k = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk_succ, ih, step_none]

theorem walk_sink (χ : I.Node → Bool) {n : I.Node} (h : I.IsSink n) (k : ℕ) :
    I.walk χ (some n) k = some n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk_succ, ih, step_sink χ h]

/-- Once the walk is not at an ordinary vertex, it stays where it is. -/
theorem walk_of_not_isOrd (χ : I.Node → Bool) {o : Option I.Node} (h : ¬ I.IsOrd o)
    (k : ℕ) : I.walk χ o k = o := by
  cases o with
  | none => exact walk_none χ k
  | some n =>
    rw [isOrd_some, not_not] at h
    exact walk_sink χ h k

theorem walk_stable (χ : I.Node → Bool) (o : Option I.Node) {j k : ℕ} (hjk : j ≤ k)
    (h : ¬ I.IsOrd (I.walk χ o j)) : I.walk χ o k = I.walk χ o j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [walk_add, walk_of_not_isOrd χ h]

/-- Either the walk stays among ordinary vertices forever, or it has a first exit. -/
theorem walk_exit_or_forever (χ : I.Node → Bool) (o : Option I.Node) :
    (∀ l, I.IsOrd (I.walk χ o l)) ∨
      ∃ k, ¬ I.IsOrd (I.walk χ o k) ∧ ∀ l < k, I.IsOrd (I.walk χ o l) := by
  classical
  by_cases h : ∃ k, ¬ I.IsOrd (I.walk χ o k)
  · right
    refine ⟨Nat.find h, Nat.find_spec h, fun l hl => ?_⟩
    by_contra hl'
    exact Nat.find_min h hl hl'
  · left
    push Not at h
    exact h

/-- If a walk reaches the sink `s` at some time, then its first exit from the ordinary
vertices is at `s`. -/
theorem exit_of_reach (χ : I.Node → Bool) (o : Option I.Node) {s : I.Node} (hs : I.IsSink s)
    {k₀ : ℕ} (hk₀ : I.walk χ o k₀ = some s) :
    ∃ k, I.walk χ o k = some s ∧ ∀ l < k, I.IsOrd (I.walk χ o l) := by
  rcases walk_exit_or_forever χ o with h | ⟨k, hk, hlt⟩
  · exact absurd (hk₀ ▸ h k₀) (by rw [isOrd_some, not_not]; exact hs)
  · refine ⟨k, ?_, hlt⟩
    have hle : k ≤ k₀ := by
      by_contra hlt'
      push Not at hlt'
      have := hlt k₀ hlt'
      rw [hk₀, isOrd_some] at this
      exact this hs
    rw [← walk_stable χ o hle hk, hk₀]

/-! ### Column vectors -/

variable (K : Type*) [Field K]

/-- The unit vector of a vertex; the deleted row `z` gives `0`. -/
def ev (o : Option I.Node) : I.Node → K := fun n => if o = some n then 1 else 0

variable {K}

theorem ev_none : ev (I := I) K none = 0 := by ext n; simp [ev]

theorem mulVec_ev_some (χ : I.Node → Bool) (κ : I.Node) :
    I.M K χ *ᵥ ev K (some κ) = ev K (I.tail κ) - ev K (I.next χ κ) := by
  ext n
  simp only [mulVec, dotProduct, ev, Option.some.injEq, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.sub_apply, M, of_apply]

/-- At an ordinary vertex the selected column is `e_v - e_{next v}`. -/
theorem mulVec_ev_ord (χ : I.Node → Bool) {o : Option I.Node} (ho : I.IsOrd o) :
    I.M K χ *ᵥ ev K o = ev K o - ev K (I.step χ o) := by
  cases o with
  | none => exact absurd ho not_isOrd_none
  | some n =>
    rw [isOrd_some] at ho
    rw [mulVec_ev_some, tail_of_not_sink ho, step_ord χ ho]

/-- A special column has only its head entry, since row `z` was deleted. -/
theorem mulVec_ev_sink (χ : I.Node → Bool) {κ : I.Node} (hκ : I.IsSink κ) :
    I.M K χ *ᵥ ev K (some κ) = -ev K (I.next χ κ) := by
  rw [mulVec_ev_some, tail_of_sink hκ, ev_none, zero_sub]

/-- Telescoping along an ordinary stretch of a walk. -/
theorem mulVec_sum_walk (χ : I.Node → Bool) (o : Option I.Node) (k : ℕ)
    (h : ∀ l < k, I.IsOrd (I.walk χ o l)) :
    I.M K χ *ᵥ (∑ l ∈ range k, ev K (I.walk χ o l)) = ev K o - ev K (I.walk χ o k) := by
  induction k with
  | zero => simp [walk_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, mulVec_add, ih (fun l hl => h l (by omega)),
      mulVec_ev_ord χ (h k (by omega)), walk_succ]
    abel

theorem sum_ev_apply (o : ℕ → Option I.Node) (s : Finset ℕ) (n : I.Node) :
    (∑ l ∈ s, ev K (o l)) n = ((s.filter (fun l => o l = some n)).card : K) := by
  rw [Finset.sum_apply, Finset.card_filter]
  push_cast
  rfl

theorem sum_ev_apply_sink (χ : I.Node → Bool) (o : Option I.Node) (k : ℕ)
    (h : ∀ l < k, I.IsOrd (I.walk χ o l)) {n : I.Node} (hn : I.IsSink n) :
    (∑ l ∈ range k, ev K (I.walk χ o l)) n = 0 := by
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro l hl
  have := h l (Finset.mem_range.1 hl)
  simp only [ev]
  rw [ite_eq_right]
  intro h'
  rw [h', isOrd_some] at this
  exact this hn

/-! ### Kernel vectors (proof of Lemma 4) -/

theorem det_eq_zero_of_kernel (χ : I.Node → Bool) {u : I.Node → K} (hu : u ≠ 0)
    (hM : I.M K χ *ᵥ u = 0) : (I.M K χ).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu, hM⟩

/-- A selection containing a closed walk of ordinary vertices is singular (a directed cycle
gives a dependence). -/
theorem det_eq_zero_of_forever [CharZero K] (χ : I.Node → Bool) (o : Option I.Node)
    (h : ∀ l, I.IsOrd (I.walk χ o l)) : (I.M K χ).det = 0 := by
  obtain ⟨j, k, hjk, heq⟩ := Finite.exists_ne_map_eq_of_infinite (I.walk χ o)
  wlog hlt : j < k generalizing j k
  · exact this k j hjk.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hjk.symm)
  set o' := I.walk χ o j
  have hper : I.walk χ o' (k - j) = o' := by
    rw [← walk_add, Nat.add_sub_cancel' hlt.le]; exact heq.symm
  have hord : ∀ l, I.IsOrd (I.walk χ o' l) := fun l => by rw [← walk_add]; exact h _
  obtain ⟨n, hn⟩ : ∃ n, o' = some n := by
    have := hord 0
    rw [walk_zero] at this
    cases ho : o' with
    | none => rw [ho] at this; exact absurd this not_isOrd_none
    | some n => exact ⟨n, rfl⟩
  refine det_eq_zero_of_kernel χ (u := ∑ l ∈ range (k - j), ev K (I.walk χ o' l)) ?_ ?_
  · intro hu
    have := congrFun hu n
    rw [sum_ev_apply, Pi.zero_apply, Nat.cast_eq_zero, Finset.card_eq_zero] at this
    have h0 : (0 : ℕ) ∈ (range (k - j)).filter (fun l => I.walk χ o' l = some n) := by
      simp only [Finset.mem_filter, Finset.mem_range, walk_zero]
      exact ⟨by omega, hn⟩
    rw [this] at h0
    simp at h0
  · rw [mulVec_sum_walk χ o' _ (fun l _ => hord l), hper, sub_self]

variable (K) in
/-- The vector `e_κ + Σ (branch vertices)` for a special color `κ`. -/
def bvec (χ : I.Node → Bool) (κ : I.Node) (k : ℕ) : I.Node → K :=
  ev K (some κ) + ∑ l ∈ range k, ev K (I.branch χ κ l)

/-- Adding the ordinary columns along a branch to its special column telescopes to
`-e_{end}`. -/
theorem mulVec_bvec (χ : I.Node → Bool) {κ : I.Node} (hκ : I.IsSink κ) (k : ℕ)
    (h : ∀ l < k, I.IsOrd (I.branch χ κ l)) :
    I.M K χ *ᵥ bvec K χ κ k = -ev K (I.branch χ κ k) := by
  rw [bvec, mulVec_add, mulVec_ev_sink χ hκ]
  unfold branch
  rw [mulVec_sum_walk χ _ k h]
  abel

theorem bvec_apply_sink (χ : I.Node → Bool) (κ : I.Node) (k : ℕ)
    (h : ∀ l < k, I.IsOrd (I.branch χ κ l)) {n : I.Node} (hn : I.IsSink n) :
    bvec K χ κ k n = if κ = n then 1 else 0 := by
  unfold bvec branch
  rw [Pi.add_apply, sum_ev_apply_sink χ _ k h hn, add_zero]
  simp [ev]

/-- A branch that returns to `z` gives a dependence. -/
theorem det_eq_zero_of_branch_none (χ : I.Node → Bool) {κ : I.Node} (hκ : I.IsSink κ) (k : ℕ)
    (h : ∀ l < k, I.IsOrd (I.branch χ κ l)) (hk : I.branch χ κ k = none) :
    (I.M K χ).det = 0 := by
  refine det_eq_zero_of_kernel χ (u := bvec K χ κ k) ?_ ?_
  · intro hu
    have := congrFun hu κ
    rw [bvec_apply_sink χ κ k h hκ, ite_eq_left rfl] at this
    exact one_ne_zero this
  · rw [mulVec_bvec χ hκ k h, hk, ev_none, neg_zero]

/-- Two branches ending at the same vertex give a dependence. -/
theorem det_eq_zero_of_same_end (χ : I.Node → Bool) {κ₁ κ₂ : I.Node} (h₁ : I.IsSink κ₁)
    (h₂ : I.IsSink κ₂) (hne : κ₁ ≠ κ₂) (k₁ k₂ : ℕ)
    (hl₁ : ∀ l < k₁, I.IsOrd (I.branch χ κ₁ l)) (hl₂ : ∀ l < k₂, I.IsOrd (I.branch χ κ₂ l))
    (heq : I.branch χ κ₁ k₁ = I.branch χ κ₂ k₂) : (I.M K χ).det = 0 := by
  refine det_eq_zero_of_kernel χ (u := bvec K χ κ₁ k₁ - bvec K χ κ₂ k₂) ?_ ?_
  · intro hu
    have := congrFun hu κ₁
    rw [Pi.sub_apply, bvec_apply_sink χ κ₁ k₁ hl₁ h₁, bvec_apply_sink χ κ₂ k₂ hl₂ h₁,
      ite_eq_left rfl, ite_eq_right hne.symm, sub_zero] at this
    exact one_ne_zero this
  · rw [mulVec_sub, mulVec_bvec χ h₁ k₁ hl₁, mulVec_bvec χ h₂ k₂ hl₂, heq, sub_self]

end Instance

end Pfaffian
