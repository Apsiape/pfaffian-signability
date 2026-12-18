import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Pi

/-!
# Inconsistent linear systems have small inconsistent subsystems

The linear-algebra heart of Proposition 3: a system of linear equations
`v ⬝ s = b` over a field is inconsistent iff `(0,1)` lies in the span of the augmented rows
`(v,b)`; and if all augmented rows lie in a subspace `H`, an inconsistent system has an
inconsistent subsystem with at most `dim H` equations.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Pfaffian

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The system `{ w.1 ⬝ s = w.2 : w ∈ W }` has a solution. -/
def Consistent (W : Set ((ι → F) × F)) : Prop :=
  ∃ s : ι → F, ∀ w ∈ W, w.1 ⬝ᵥ s = w.2

/-- The residual functional `(v,b) ↦ v ⬝ s - b`. -/
def residual (s : ι → F) : ((ι → F) × F) →ₗ[F] F where
  toFun w := w.1 ⬝ᵥ s - w.2
  map_add' w w' := by simp [add_dotProduct]; ring
  map_smul' c w := by simp [smul_dotProduct]; ring

theorem consistent_iff_notMem_span (W : Set ((ι → F) × F)) :
    Consistent W ↔ ((0 : ι → F), (1 : F)) ∉ Submodule.span F W := by
  constructor
  · rintro ⟨s, hs⟩ hmem
    have hle : Submodule.span F W ≤ LinearMap.ker (residual s) := by
      rw [Submodule.span_le]
      intro w hw
      simp [residual, hs w hw]
    have := hle hmem
    simp [residual] at this
  · intro hnot
    obtain ⟨f, hf0, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    set c := f ((0 : ι → F), (1 : F)) with hc
    refine ⟨fun i => -(f (Pi.single i 1, 0)) / c, fun w hw => ?_⟩
    have hfw : f w = 0 := by
      have : f w ∈ (Submodule.span F W).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span hw)
      rw [hfW] at this
      simpa using this
    have hdecomp : w = ∑ i, w.1 i • ((Pi.single i 1 : ι → F), (0 : F)) +
        w.2 • ((0 : ι → F), (1 : F)) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    have hfw' : f w = ∑ i, w.1 i * f (Pi.single i 1, 0) + w.2 * c := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_smul]
      simp only [map_smul, smul_eq_mul, hc]
    rw [hfw'] at hfw
    simp only [dotProduct]
    have : ∑ i, w.1 i * (-f (Pi.single i 1, 0) / c) =
        (∑ i, w.1 i * f (Pi.single i 1, 0)) * (-1 / c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this]
    field_simp
    linear_combination -hfw

/-- An inconsistent system whose augmented rows lie in a subspace `H` has an inconsistent
subsystem with at most `dim H` equations. -/
theorem exists_small_inconsistent (H : Submodule F ((ι → F) × F)) (W : Set ((ι → F) × F))
    (hW : W ⊆ H) (hinc : ¬ Consistent W) :
    ∃ W' : Finset ((ι → F) × F), (W' : Set _) ⊆ W ∧ W'.card ≤ Module.finrank F H ∧
      ¬ Consistent (W' : Set ((ι → F) × F)) := by
  obtain ⟨b, hbW, hspan, hli⟩ := exists_linearIndependent F W
  have hfin : b.Finite := hli.setFinite
  have : Fintype b := hfin.fintype
  refine ⟨b.toFinset, by simpa using hbW, ?_, ?_⟩
  · have h1 : Module.finrank F (Submodule.span F b) = b.toFinset.card :=
      finrank_span_set_eq_card hli
    have h2 : Submodule.span F b ≤ H := by
      rw [Submodule.span_le]; exact hbW.trans hW
    rw [← h1]
    exact Submodule.finrank_mono h2
  · rw [consistent_iff_notMem_span] at hinc ⊢
    push Not at hinc ⊢
    rw [Set.coe_toFinset, hspan]
    exact hinc

/-- Without restriction on the rows: at most `(number of unknowns) + 1` equations. -/
theorem exists_small_inconsistent_top (W : Set ((ι → F) × F)) (hinc : ¬ Consistent W) :
    ∃ W' : Finset ((ι → F) × F), (W' : Set _) ⊆ W ∧ W'.card ≤ Fintype.card ι + 1 ∧
      ¬ Consistent (W' : Set ((ι → F) × F)) := by
  obtain ⟨W', h1, h2, h3⟩ := exists_small_inconsistent ⊤ W (fun _ _ => trivial) hinc
  refine ⟨W', h1, ?_, h3⟩
  rw [finrank_top, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_self] at h2
  exact h2

/-- A subsystem of a consistent system is consistent. -/
theorem Consistent.mono {W W' : Set ((ι → F) × F)} (h : Consistent W) (hW : W' ⊆ W) :
    Consistent W' := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun w hw => hs w (hW hw)⟩

end Pfaffian
