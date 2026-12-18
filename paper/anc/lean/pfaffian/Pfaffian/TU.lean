import Pfaffian.Theorem1
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Total unimodularity

A matrix all of whose columns have the form `e_t - e_h` (with `e_z = 0` for the deleted row,
so a column may also be `e_t`, `-e_h` or `0`) is totally unimodular: "expand a square
submatrix along a column with at most one nonzero; if no such column exists its column sums
vanish".  Both matrices of the construction are of this form.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

variable {K : Type*} [Field K]

/-- Every column is `e_t - e_h` for some `t, h : Option rows` (`none` is the deleted row). -/
def IsIncidenceLike {m n : Type*} [DecidableEq m] (A : Matrix m n K) : Prop :=
  ∀ j, ∃ t h : Option m, ∀ i, A i j = (if t = some i then 1 else 0) - (if h = some i then 1 else 0)

/-- Preimage of an optional row under an injective map. -/
noncomputable def optPre {α β : Type*} (f : α → β) (o : Option β) : Option α := by
  classical
  exact o.bind fun r => if h : ∃ a, f a = r then some h.choose else none

theorem optPre_eq_some {α β : Type*} {f : α → β} (hf : f.Injective) (o : Option β) (a : α) :
    optPre f o = some a ↔ o = some (f a) := by
  classical
  unfold optPre
  cases o with
  | none => simp
  | some r =>
    simp only [Option.bind_some, Option.some.injEq]
    split_ifs with h
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact h.choose_spec.symm
      · rintro rfl; exact hf h.choose_spec
    · simp only [false_iff]
      rintro rfl; exact h ⟨a, rfl⟩

theorem IsIncidenceLike.submatrix {m n m' n' : Type*} [DecidableEq m] [DecidableEq m']
    {A : Matrix m n K} (hA : IsIncidenceLike A)
    {f : m' → m} (hf : f.Injective) (g : n' → n) : IsIncidenceLike (A.submatrix f g) := by
  intro j
  obtain ⟨t, h, hth⟩ := hA (g j)
  refine ⟨optPre f t, optPre f h, fun i => ?_⟩
  rw [submatrix_apply, hth]
  simp only [optPre_eq_some hf]

theorem signType_range_mul {a b : K} (ha : a ∈ Set.range (SignType.cast : SignType → K))
    (hb : b ∈ Set.range (SignType.cast : SignType → K)) :
    a * b ∈ Set.range (SignType.cast : SignType → K) := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨s', rfl⟩ := hb
  exact ⟨s * s', by simp⟩

theorem neg_one_pow_mem_range (p : ℕ) :
    ((-1 : K) ^ p) ∈ Set.range (SignType.cast : SignType → K) := by
  induction p with
  | zero => exact ⟨1, by simp⟩
  | succ p ih =>
    rw [pow_succ]
    exact signType_range_mul ih ⟨-1, by simp⟩

/-- Square incidence-like matrices have determinant `0, 1` or `-1`. -/
theorem det_mem_of_isIncidenceLike : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) K),
    IsIncidenceLike B → B.det ∈ Set.range (SignType.cast : SignType → K) := by
  intro k
  induction k with
  | zero => intro B _; exact ⟨1, by simp [det_isEmpty]⟩
  | succ k ih =>
    intro B hB
    have hzero : (0 : K) ∈ Set.range (SignType.cast : SignType → K) := ⟨0, by simp⟩
    choose t h hth using hB
    -- a zero column
    by_cases hA : ∃ j, t j = h j
    · obtain ⟨j, hj⟩ := hA
      rw [det_eq_zero_of_column_eq_zero j (fun i => by rw [hth, hj, sub_self])]
      exact hzero
    push Not at hA
    -- a column with a single nonzero entry
    by_cases hS : ∃ j i₀, (t j = some i₀ ∧ h j = none) ∨ (t j = none ∧ h j = some i₀)
    · obtain ⟨j, i₀, hji⟩ := hS
      have hsingle : ∀ i, i ≠ i₀ → B i j = 0 := by
        intro i hi
        rw [hth]
        rcases hji with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Ne.symm hi]
      have hval : B i₀ j ∈ Set.range (SignType.cast : SignType → K) := by
        rw [hth]
        rcases hji with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨1, by simp [h1, h2]⟩
        · exact ⟨-1, by simp [h1, h2]⟩
      rw [det_succ_column B j, Finset.sum_eq_single i₀]
      · refine signType_range_mul (signType_range_mul (neg_one_pow_mem_range _) hval) ?_
        apply ih
        exact IsIncidenceLike.submatrix (fun j => ⟨t j, h j, hth j⟩) Fin.succAbove_right_injective _
      · intro i _ hi; rw [hsingle i hi, mul_zero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    -- every column has a `+1` and a `-1`: the column sums vanish
    push Not at hS
    have hsum : (fun _ => (1 : K)) ᵥ* B = 0 := by
      funext j
      simp only [vecMul, dotProduct, one_mul, Pi.zero_apply]
      obtain ⟨a, ha⟩ : ∃ a, t j = some a := by
        cases htj : t j with
        | none =>
          cases hhj : h j with
          | none => exact absurd (htj.trans hhj.symm) (hA j)
          | some b => exact absurd hhj ((hS j b).2 htj)
        | some a => exact ⟨a, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, h j = some b := by
        cases hhj : h j with
        | none => exact absurd hhj ((hS j a).1 ha)
        | some b => exact ⟨b, rfl⟩
      simp only [hth, ha, hb, Option.some.injEq, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, sub_self]
    have : B.det = 0 :=
      Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun _ => 1, fun h0 => one_ne_zero (congrFun h0 0), hsum⟩
    rw [this]
    exact hzero

/-- Incidence-like matrices are totally unimodular. -/
theorem IsIncidenceLike.isTotallyUnimodular {m n : Type*} [DecidableEq m] {A : Matrix m n K}
    (hA : IsIncidenceLike A) : A.IsTotallyUnimodular := by
  intro k f g hf _
  exact det_mem_of_isIncidenceLike k _ (hA.submatrix hf g)

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] (I : Instance V)

theorem A_isIncidenceLike : IsIncidenceLike (I.A K) :=
  fun c => ⟨I.tail c.1, I.head c.1 c.2, fun _ => rfl⟩

theorem P_isIncidenceLike : IsIncidenceLike (I.P K) :=
  fun c => ⟨some c.1, none, fun n => by simp [P]⟩

/-- Both matrices of the reduction are totally unimodular. -/
theorem A_isTotallyUnimodular : (I.A K).IsTotallyUnimodular :=
  (I.A_isIncidenceLike).isTotallyUnimodular

theorem P_isTotallyUnimodular : (I.P K).IsTotallyUnimodular :=
  (I.P_isIncidenceLike).isTotallyUnimodular

end Instance

end Pfaffian
