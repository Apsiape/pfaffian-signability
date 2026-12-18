import Pfaffian.Network

/-!
# Two nonzeros per column: always `P₀`

For a matrix with unit diagonal, at most two nonzeros per column (including the diagonal) and
off-diagonal entries in `{0, 1, -1}`, every principal minor is nonnegative.

The paper argues by the product formula over the cycles of the functional graph `j → i`.
We prove the conclusion by a short induction that contracts one arc at a time: eliminate the
off-diagonal entry of the first column by a row operation and expand.  This keeps the class
"each column is either `e_j + w e_i` with `w ∈ W`, or `d e_j` with `d ∈ D`" (a closing cycle
produces the factor `1 - w w'`, the paper's factor `1 ± ∏`).  Instantiating `(W, D)` gives
* `P₀` for all off-diagonal entries of absolute value at most one (`isP0_of_good`), and
* for `{0, ±1}` entries, every principal minor is `0` or a power of two
  (`principal_minor_zero_or_pow_two`, "each factor is zero or two").
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

section Param

variable {K : Type*} [Field K]

/-- Closure properties of an admissible set `W` of off-diagonal weights, `D` of diagonal values
of closed columns, and `S` of determinant values. -/
structure Admissible (W D S : K → Prop) : Prop where
  one_S : S 1
  mul_S : ∀ d s, D d → S s → S (d * s)
  one_D : D 1
  zero_W : W 0
  neg_mul_W : ∀ w v, W w → W v → W (-(w * v))
  closing_D : ∀ w v, W w → W v → D (1 - w * v)

/-- Column `j` is `e_j + w e_i` with `W w`, or `d e_j` with `D d`. -/
def GoodColP (W D : K → Prop) {ι : Type*} (N : Matrix ι ι K) (j : ι) : Prop :=
  (N j j = 1 ∧ (∃ f, ∀ r, r ≠ j → r ≠ f → N r j = 0) ∧ ∀ r, r ≠ j → W (N r j)) ∨
    (D (N j j) ∧ ∀ r, r ≠ j → N r j = 0)

def GoodP (W D : K → Prop) {ι : Type*} (N : Matrix ι ι K) : Prop := ∀ j, GoodColP W D N j

theorem GoodP.submatrix {W D : K → Prop} {ι ι' : Type*} {N : Matrix ι ι K} (hN : GoodP W D N)
    {f : ι' → ι} (hf : f.Injective) : GoodP W D (N.submatrix f f) := by
  classical
  intro j
  rcases hN (f j) with ⟨h1, ⟨F, hF⟩, habs⟩ | ⟨h1, h2⟩
  · left
    refine ⟨h1, ?_, fun r hr => habs _ (hf.ne hr)⟩
    by_cases hpre : ∃ r₀, f r₀ = F
    · obtain ⟨r₀, hr₀⟩ := hpre
      exact ⟨r₀, fun r hr hr' => hF _ (hf.ne hr) (by rw [← hr₀]; exact hf.ne hr')⟩
    · push Not at hpre
      exact ⟨j, fun r hr _ => hF _ (hf.ne hr) (hpre r)⟩
  · right
    exact ⟨h1, fun r hr => h2 _ (hf.ne hr)⟩

/-- Expansion along a first column whose only nonzero entry is the diagonal one. -/
theorem det_of_col_zero {n : ℕ} (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : ∀ r, r ≠ 0 → N r 0 = 0) : N.det = N 0 0 * (N.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_column_zero, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr; rw [h r hr]; simp
  · simp

/-- **Contraction induction**: the determinant of a matrix in the class lies in `S`. -/
theorem det_mem_of_goodP {W D S : K → Prop} (hA : Admissible W D S) :
    ∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) K), GoodP W D N → S N.det := by
  intro n
  induction n with
  | zero => intro N _; rw [det_isEmpty]; exact hA.one_S
  | succ n ih =>
    intro N hN
    have hsub : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) K, GoodP W D M →
        S (M.submatrix Fin.succ Fin.succ).det :=
      fun M hM => ih _ (hM.submatrix (Fin.succ_injective _))
    rcases hN 0 with ⟨h00, ⟨F, hF⟩, habs⟩ | ⟨h00, hcol⟩
    swap
    · rw [det_of_col_zero N hcol]; exact hA.mul_S _ _ h00 (hsub N hN)
    by_cases hF0 : F = 0 ∨ N F 0 = 0
    · have hcol : ∀ r, r ≠ 0 → N r 0 = 0 := by
        intro r hr
        by_cases hrF : r = F
        · rcases hF0 with h | h
          · exact absurd (hrF.trans h) hr
          · rw [hrF]; exact h
        · exact hF r hr hrF
      rw [det_of_col_zero N hcol, h00]; exact hA.mul_S _ _ hA.one_D (hsub N hN)
    push Not at hF0
    obtain ⟨hF0, hw0⟩ := hF0
    set w := N F 0 with hw
    have hwW : W w := habs F hF0
    -- eliminate the entry `w` by a row operation
    set N' := N.updateRow F (N F + (-w) • N 0) with hN'
    have hdet : N.det = N'.det := (det_updateRow_add_smul_self N hF0 (-w)).symm
    have hN'apply : ∀ r c, N' r c = if r = F then N F c - w * N 0 c else N r c := by
      intro r c
      simp only [N', updateRow_apply]
      split_ifs <;> simp [sub_eq_add_neg]
    have hcol' : ∀ r, r ≠ 0 → N' r 0 = 0 := by
      intro r hr
      rw [hN'apply]
      split_ifs with hrF
      · rw [h00, ← hw]; ring
      · exact hF r hr hrF
    have h00' : N' 0 0 = 1 := by rw [hN'apply, ite_eq_right (Ne.symm hF0), h00]
    rw [hdet, det_of_col_zero N' hcol', h00', one_mul]
    apply ih
    -- the contracted matrix is again in the class
    intro c
    set C := c.succ with hC
    have hC0 : C ≠ 0 := Fin.succ_ne_zero c
    have happ : ∀ r, (N'.submatrix Fin.succ Fin.succ) r c =
        if r.succ = F then N F C - w * N 0 C else N r.succ C := fun r => hN'apply _ _
    have hsucc : ∀ r, r ≠ c → r.succ ≠ C := fun r hr h => hr (Fin.succ_injective _ h)
    rcases hN C with ⟨h1, ⟨G, hG⟩, habsC⟩ | ⟨h1, h2⟩
    · by_cases hv : N 0 C = 0
      · -- column unchanged
        left
        refine ⟨?_, ?_, ?_⟩
        · rw [happ]; split_ifs with h
          · rw [hv, mul_zero, sub_zero, ← h]; exact h1
          · exact h1
        · by_cases hG0 : G = 0
          · refine ⟨c, fun r hr _ => ?_⟩
            rw [happ]
            have hz : N r.succ C = 0 := hG _ (hsucc r hr) (by rw [hG0]; exact Fin.succ_ne_zero r)
            split_ifs with h
            · rw [hv, mul_zero, sub_zero, ← h]; exact hz
            · exact hz
          · refine ⟨G.pred hG0, fun r hr hr' => ?_⟩
            have hne : r.succ ≠ G := fun h => hr' (Fin.succ_injective _ (by rw [Fin.succ_pred]; exact h))
            have hz : N r.succ C = 0 := hG _ (hsucc r hr) hne
            rw [happ]
            split_ifs with h
            · rw [hv, mul_zero, sub_zero, ← h]; exact hz
            · exact hz
        · intro r hr
          rw [happ]
          split_ifs with h
          · rw [hv, mul_zero, sub_zero, ← h]; exact habsC _ (hsucc r hr)
          · exact habsC _ (hsucc r hr)
      · -- the off-diagonal entry of column `C` is in row `0`
        have hG0 : ∀ r, r ≠ C → r ≠ 0 → N r C = 0 := by
          intro r hrC hr0
          by_contra hne
          have hrG : r = G := by by_contra h; exact hne (hG r hrC h)
          have h0G : (0 : Fin (n + 1)) = G := by
            by_contra h; exact hv (hG 0 (Ne.symm hC0) h)
          exact hr0 (hrG.trans h0G.symm)
        have hvW : W (N 0 C) := habsC 0 (Ne.symm hC0)
        by_cases hCF : C = F
        · -- closing a cycle: the column becomes `(1 - w v) e_c`
          right
          refine ⟨?_, ?_⟩
          · rw [happ, ite_eq_left (hC.symm.trans hCF), ← hCF, h1]
            exact hA.closing_D _ _ hwW hvW
          · intro r hr
            rw [happ, ite_eq_right (fun h => hsucc r hr (h.trans hCF.symm))]
            exact hG0 _ (hsucc r hr) (Fin.succ_ne_zero r)
        · -- redirect: the arc `C → 0` becomes `C → F` with weight `-w v`
          left
          refine ⟨?_, ⟨F.pred hF0, fun r hr hr' => ?_⟩, fun r hr => ?_⟩
          · rw [happ, ite_eq_right (fun h => hCF (hC ▸ h))]; exact h1
          · have hne : r.succ ≠ F :=
              fun h => hr' (Fin.succ_injective _ (by rw [Fin.succ_pred]; exact h))
            rw [happ, ite_eq_right hne]
            exact hG0 _ (hsucc r hr) (Fin.succ_ne_zero r)
          · rw [happ]
            split_ifs with h
            · rw [hG0 F (Ne.symm hCF) hF0, zero_sub]; exact hA.neg_mul_W _ _ hwW hvW
            · rw [hG0 _ (hsucc r hr) (Fin.succ_ne_zero r)]; exact hA.zero_W
    · -- a column `d e_C`: unchanged
      have hv : N 0 C = 0 := h2 0 (Ne.symm hC0)
      right
      refine ⟨?_, fun r hr => ?_⟩
      · rw [happ]; split_ifs with h
        · rw [hv, mul_zero, sub_zero, ← h]; exact h1
        · exact h1
      · rw [happ]; split_ifs with h
        · rw [hv, mul_zero, sub_zero, ← h]; exact h2 _ (hsucc r hr)
        · exact h2 _ (hsucc r hr)

/-- At most two nonzeros in a column with diagonal one: at most one off-diagonal nonzero. -/
theorem exists_single_offdiag {ι : Type*} [DecidableEq ι] (N : Matrix ι ι K)
    (hdiag : ∀ i, N i i = 1) (hcol : ∀ j, ∃ S : Finset ι, S.card ≤ 2 ∧ ∀ r ∉ S, N r j = 0)
    (j : ι) : ∃ f, ∀ r, r ≠ j → r ≠ f → N r j = 0 := by
  obtain ⟨S, hS, hz⟩ := hcol j
  have hj : j ∈ S := by
    by_contra h; have := hz j h; rw [hdiag] at this; exact one_ne_zero this
  have hcard : (S.erase j).card ≤ 1 := by rw [Finset.card_erase_of_mem hj]; omega
  have : Nonempty ι := ⟨j⟩
  obtain ⟨f, hf⟩ := Finset.card_le_one_iff_subset_singleton.1 hcard
  refine ⟨f, fun r hr hr' => hz r fun hrS => hr' ?_⟩
  have : r ∈ S.erase j := Finset.mem_erase.2 ⟨hr, hrS⟩
  simpa using hf this

theorem det_mem_of_goodP' {W D S : K → Prop} (hA : Admissible W D S) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (N : Matrix ι ι K) (hN : GoodP W D N) : S N.det := by
  let e := Fintype.equivFin ι
  have := det_mem_of_goodP hA _ (N.submatrix e.symm e.symm) (hN.submatrix e.symm.injective)
  rwa [det_submatrix_equiv_self] at this

end Param

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Weights of absolute value at most one, nonnegative closed diagonals, nonnegative
determinants. -/
theorem admissible_nonneg :
    Admissible (fun w : K => |w| ≤ 1) (fun d => 0 ≤ d) (fun s => 0 ≤ s) where
  one_S := zero_le_one
  mul_S _ _ hd hs := mul_nonneg hd hs
  one_D := zero_le_one
  zero_W := by simp
  neg_mul_W w v hw hv := by
    rw [abs_neg, abs_mul]
    calc |w| * |v| ≤ 1 * 1 := mul_le_mul hw hv (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  closing_D w v hw hv := by
    have h1 : |w * v| ≤ 1 := by
      rw [abs_mul]
      calc |w| * |v| ≤ 1 * 1 := mul_le_mul hw hv (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have := le_abs_self (w * v)
    linarith

/-- Column `j` is `e_j + w e_i` with `|w| ≤ 1`, or `d e_j` with `d ≥ 0`. -/
abbrev Good {ι : Type*} (N : Matrix ι ι K) : Prop :=
  GoodP (fun w : K => |w| ≤ 1) (fun d => 0 ≤ d) N

theorem det_nonneg_of_good {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι K)
    (hN : Good N) : 0 ≤ N.det :=
  det_mem_of_goodP' admissible_nonneg N hN

/-- Generalized form: unit diagonal, at most one off-diagonal nonzero per column, all of
absolute value at most one. -/
theorem isP0_of_good {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι K) (hN : Good N) :
    IsP0 N :=
  fun _ => det_nonneg_of_good _ (GoodP.submatrix hN Subtype.val_injective)

/-- **Section 5**: a `{0, ±1}` matrix with diagonal one and at most two nonzeros per
column (including the diagonal) is a `P₀`-matrix. -/
theorem isP0_of_two_nonzeros {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι K)
    (hdiag : ∀ i, N i i = 1) (hent : ∀ i j, N i j = 0 ∨ N i j = 1 ∨ N i j = -1)
    (hcol : ∀ j, ∃ S : Finset ι, S.card ≤ 2 ∧ ∀ r ∉ S, N r j = 0) : IsP0 N := by
  apply isP0_of_good
  intro j
  left
  refine ⟨hdiag j, exists_single_offdiag N hdiag hcol j, fun r _ => ?_⟩
  rcases hent r j with h | h | h <;> simp [h]

end Ordered

section PowTwo

variable {K : Type*} [Field K]

/-- Weights in `{0, ±1}`, closed diagonals in `{0, 1, 2}`, determinants `0` or `2^k`. -/
theorem admissible_pow_two :
    Admissible (fun w : K => w = 0 ∨ w = 1 ∨ w = -1) (fun d => d = 0 ∨ d = 1 ∨ d = 2)
      (fun s => s = 0 ∨ ∃ k : ℕ, s = 2 ^ k) where
  one_S := Or.inr ⟨0, by simp⟩
  mul_S d s hd hs := by
    rcases hd with rfl | rfl | rfl
    · left; simp
    · rwa [one_mul]
    · rcases hs with rfl | ⟨k, rfl⟩
      · left; simp
      · right; exact ⟨k + 1, by ring⟩
  one_D := Or.inr (Or.inl rfl)
  zero_W := Or.inl rfl
  neg_mul_W w v hw hv := by
    rcases hw with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp
  closing_D w v hw hv := by
    rcases hw with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> norm_num

/-- **Section 5** ("each factor is zero or two"): for a `{0, ±1}` matrix with diagonal one
and at most two nonzeros per column, every principal minor is `0` or a power of `2`. -/
theorem principal_minor_zero_or_pow_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι K) (hdiag : ∀ i, N i i = 1) (hent : ∀ i j, N i j = 0 ∨ N i j = 1 ∨ N i j = -1)
    (hcol : ∀ j, ∃ S : Finset ι, S.card ≤ 2 ∧ ∀ r ∉ S, N r j = 0) (J : Finset ι) :
    (N.submatrix ((↑) : J → ι) ((↑) : J → ι)).det = 0 ∨
      ∃ k : ℕ, (N.submatrix ((↑) : J → ι) ((↑) : J → ι)).det = 2 ^ k := by
  apply det_mem_of_goodP' admissible_pow_two
  apply GoodP.submatrix _ Subtype.val_injective
  intro j
  left
  exact ⟨hdiag j, exists_single_offdiag N hdiag hcol j, fun r _ => hent r j⟩

end PowTwo

end Pfaffian
