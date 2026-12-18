import Pfaffian.Network

/-!
# The network matrix is totally unimodular

"Replacing arbitrary columns `I` by equally many alternatives `J` likewise gives `det N[I,J]`
up to sign as a ratio of an incidence minor to `det B`."  For rows `f` and columns `g`, the
matrix `B⁻¹ A[cols]` with `cols` = the baseline columns outside the range of `f` together with
the alternatives `g` is block triangular with blocks `I` and `N[f, g]`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] {I : Instance V} {K : Type*} [Field K]

/-- **`N` is totally unimodular**. -/
theorem N_isTotallyUnimodular : (I.N K).IsTotallyUnimodular := by
  classical
  intro k f g hf _
  let Rc := {n : I.Node // n ∉ Set.range f}
  -- `e : Rc ⊕ Fin k ≃ Node`, `inl r ↦ r`, `inr i ↦ f i`
  let e : Rc ⊕ Fin k ≃ I.Node :=
    (Equiv.sumComm Rc (Fin k)).trans ((Equiv.sumCongr (Equiv.ofInjective f hf)
      (Equiv.refl Rc)).trans (Equiv.sumCompl fun n => n ∈ Set.range f))
  have he_inl : ∀ r : Rc, e (.inl r) = r.1 := fun _ => rfl
  have he_inr : ∀ i : Fin k, e (.inr i) = f i := fun _ => rfl
  let σ : Rc ⊕ Fin k → I.Node × Bool := Sum.elim (fun r => (r.1, false)) (fun j => (g j, true))
  have hBunit : IsUnit (I.B K).det := by rw [det_B]; exact isUnit_one
  -- `B⁻¹ A[σ]`
  have hY : ∀ n c, ((I.B K)⁻¹ * (I.A K).submatrix id σ) n c =
      Sum.elim (fun r => (1 : Matrix I.Node I.Node K) n r.1) (fun j => I.N K n (g j)) c := by
    intro n c
    rcases c with r | j
    · simp only [Sum.elim_inl]
      rw [← nonsing_inv_mul (I.B K) hBunit, mul_apply, mul_apply]
      rfl
    · simp only [Sum.elim_inr]
      rw [N_eq, mul_apply, mul_apply]
      rfl
  have hZ : ((I.B K)⁻¹ * (I.A K).submatrix id σ).submatrix e id =
      Matrix.fromBlocks 1 ((I.N K).submatrix Subtype.val g) 0 ((I.N K).submatrix f g) := by
    ext (r | i) (r' | j)
    · simp only [submatrix_apply, id, hY, he_inl, Sum.elim_inl, fromBlocks_apply₁₁,
        Matrix.one_apply]
      by_cases h : r = r'
      · subst h; simp
      · rw [ite_eq_right (fun h' => h (Subtype.ext h')), ite_eq_right h]
    · simp only [submatrix_apply, id, hY, he_inl, Sum.elim_inr, fromBlocks_apply₁₂]
    · simp only [submatrix_apply, id, hY, he_inr, Sum.elim_inl, fromBlocks_apply₂₁,
        Matrix.one_apply, Matrix.zero_apply]
      rw [ite_eq_right]
      intro h
      exact r'.2 ⟨i, h⟩
    · simp only [submatrix_apply, id, hY, he_inr, Sum.elim_inr, fromBlocks_apply₂₂]
  have hdetZ := congrArg Matrix.det hZ
  rw [det_fromBlocks_zero₂₁, det_one, one_mul, ← submatrix_mul_equiv _ _ e e id, det_mul,
    det_submatrix_equiv_self, det_nonsing_inv, det_B, Ring.inverse_one, one_mul] at hdetZ
  rw [← hdetZ]
  exact (isTotallyUnimodular_iff_fintype _).1 (I.A_isTotallyUnimodular (K := K)) _ e σ

end Instance

end Pfaffian
