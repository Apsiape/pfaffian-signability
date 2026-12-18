import Pfaffian.LinkageTree

/-!
# Proposition "Four common bases" and the baseline

Write `T_J` for the selection switching exactly the colors `J` from the baseline.  A negative
tree is `T_{S ∪ R}` with `S` the two special colors; together with `T_∅`, `T_R`, `T_S` (all of
sign `+1`) it forms a family of four common bases in which every column occurs an even number
of times, so no signing makes the four products agree.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] {I : Instance V} {K : Type*} [Field K]

variable (I) in
/-- The baseline `T_∅`: the first head of every color. -/
def baseline : I.Node → Bool := fun _ => false

variable (I) in
/-- `T_S`: switch only the two special colors. -/
def specialSel : I.Node → Bool := fun κ => decide (I.IsSink κ)

variable (I) in
/-- `T_R`: the ordinary choices of `χ`, special colors at baseline. -/
def ordPart (χ : I.Node → Bool) : I.Node → Bool := fun κ => χ κ && !decide (I.IsSink κ)

/-- A selection that is at baseline on every ordinary color has no closed walk. -/
theorem acyclic_of_ord_baseline (χ : I.Node → Bool) (hχ : ∀ κ, ¬ I.IsSink κ → χ κ = false) :
    ∀ nd, ¬ I.IsSink nd → ∃ k, ¬ I.IsOrd (I.walk χ (some nd) k) := by
  have h1 : ∀ nd, ¬ I.IsSink nd → I.walk χ (some nd) 1 = I.head nd false := by
    intro nd hnd
    rw [walk_succ, walk_zero, step_ord χ hnd]
    unfold next; rw [hχ nd hnd]
  intro nd hnd
  cases nd with
  | c1 => exact ⟨1, by rw [h1 _ hnd]; simp [head, isOrd_some, isSink_vy]⟩
  | c2 => exact ⟨1, by rw [h1 _ hnd]; simp [head, isOrd_some, isSink_vx]⟩
  | p => exact ⟨1, by rw [h1 _ hnd]; exact not_isOrd_none⟩
  | q => exact ⟨1, by rw [h1 _ hnd]; exact not_isOrd_none⟩
  | t e => exact ⟨1, by rw [h1 _ hnd]; exact not_isOrd_none⟩
  | v u =>
    have hux : u ≠ I.x := fun h => hnd (Or.inl (by rw [h]))
    have huy : u ≠ I.y := fun h => hnd (Or.inr (by rw [h]))
    refine ⟨2, ?_⟩
    rw [walk_succ, h1 _ hnd, head_v_false hux huy, step_ord χ (not_isSink_t _)]
    unfold next
    rw [hχ _ (not_isSink_t _)]
    exact not_isOrd_none

/-- The baseline is a tree of sign `+1`. -/
theorem det_baseline : (I.M K I.baseline).det = 1 := by
  have h := det_of_reaches (K := K) I.baseline
    (acyclic_of_ord_baseline _ fun _ _ => rfl) (s₁ := I.y) (s₂ := I.x)
    ⟨0, by simp [branch, walk_zero, next, baseline, head_vy]⟩
    ⟨0, by simp [branch, walk_zero, next, baseline, head_vx]⟩ (Or.inr rfl) (Or.inl rfl)
    I.hxy.symm
  rw [h, ite_eq_left rfl]

/-- `T_S` is a tree of sign `+1`: the entrances lead directly to `y` and `x`. -/
theorem det_specialSel : (I.M K I.specialSel).det = 1 := by
  have hord : ∀ κ, ¬ I.IsSink κ → I.specialSel κ = false := by
    intro κ hκ; simp [specialSel, hκ]
  have h := det_of_reaches (K := K) I.specialSel (acyclic_of_ord_baseline _ hord)
    (s₁ := I.y) (s₂ := I.x)
    ⟨1, by
      simp only [branch, next, specialSel, decide_eq_true isSink_vy, head_vy, ite_true]
      rw [walk_succ, walk_zero, step_ord _ not_isSink_c1]
      simp [next, hord _ not_isSink_c1, head]⟩
    ⟨1, by
      simp only [branch, next, specialSel, decide_eq_true isSink_vx, head_vx, ite_true]
      rw [walk_succ, walk_zero, step_ord _ not_isSink_c2]
      simp [next, hord _ not_isSink_c2, head]⟩
    (Or.inr rfl) (Or.inl rfl) I.hxy.symm
  rw [h, ite_eq_left rfl]

theorem step_ordPart (χ : I.Node → Bool) : I.step (I.ordPart χ) = I.step χ := by
  funext o
  cases o with
  | none => rfl
  | some nd =>
    by_cases h : I.IsSink nd
    · rw [step_sink _ h, step_sink _ h]
    · rw [step_ord _ h, step_ord _ h]
      simp [next, ordPart, h]

theorem walk_ordPart (χ : I.Node → Bool) : I.walk (I.ordPart χ) = I.walk χ := by
  funext o k
  simp only [walk, step_ordPart]

/-- `T_R` is a tree of sign `+1` whenever the ordinary choices come from a tree. -/
theorem det_ordPart [CharZero K] (χ : I.Node → Bool) (hd : (I.M K χ).det ≠ 0) :
    (I.M K (I.ordPart χ)).det = 1 := by
  have hacyc : ∀ nd, ¬ I.IsSink nd → ∃ k, ¬ I.IsOrd (I.walk (I.ordPart χ) (some nd) k) := by
    intro nd _
    rw [walk_ordPart]
    rcases walk_exit_or_forever χ (some nd) with h | ⟨k, hk, -⟩
    · exact absurd (det_eq_zero_of_forever χ _ h) hd
    · exact ⟨k, hk⟩
  have h := det_of_reaches (K := K) (I.ordPart χ) hacyc (s₁ := I.y) (s₂ := I.x)
    ⟨0, by simp [branch, walk_zero, next, ordPart, isSink_vy, head_vy]⟩
    ⟨0, by simp [branch, walk_zero, next, ordPart, isSink_vx, head_vx]⟩
    (Or.inr rfl) (Or.inl rfl) I.hxy.symm
  rw [h, ite_eq_left rfl]

/-- A negative tree switches both special colors. -/
theorem negative_switches_specials [CharZero K] (χ : I.Node → Bool)
    (hd : (I.M K χ).det = -1) : χ (.v I.y) = true ∧ χ (.v I.x) = true := by
  have hd0 : (I.M K χ).det ≠ 0 := by rw [hd]; norm_num
  rcases lemma4 χ hd0 with ⟨-, -, h1⟩ | ⟨hyx, hxy', -⟩
  · rw [h1] at hd; norm_num at hd
  constructor
  · by_contra hχ
    rw [Bool.not_eq_true] at hχ
    obtain ⟨k, hk⟩ := hyx
    simp only [branch, next, hχ, head_vy] at hk
    rw [ite_eq_right (by simp), walk_sink χ isSink_vy] at hk
    exact I.hxy (Node.v.inj (Option.some.inj hk)).symm
  · by_contra hχ
    rw [Bool.not_eq_true] at hχ
    obtain ⟨k, hk⟩ := hxy'
    simp only [branch, next, hχ, head_vx] at hk
    rw [ite_eq_right (by simp), walk_sink χ isSink_vx] at hk
    exact I.hxy (Node.v.inj (Option.some.inj hk))

/-- The product of the column signs over a selection. -/
theorem prod_Tsel (ε : I.Node × Bool → K) (χ : I.Node → Bool) :
    ∏ c ∈ I.Tsel χ, ε c = ∏ κ, ε (κ, χ κ) := by
  rw [Tsel, Finset.prod_image (fun a _ b _ h => I.sel_injective χ h)]
  rfl

/-- **Proposition (Four common bases)**, explicit form: for a negative tree
`T_{S∪R} = Tsel χ`, the selections `T_∅ = baseline`, `T_R = ordPart χ`, `T_S = specialSel`
are common bases with `d = +1`, the four are distinct, every column occurs an even number of
times among them, and no signing makes the four signed products equal. -/
theorem four_common_bases_explicit [CharZero K] (χ : I.Node → Bool) (hd : (I.M K χ).det = -1) :
    (I.M K I.baseline).det = 1 ∧ (I.M K (I.ordPart χ)).det = 1 ∧
    (I.M K I.specialSel).det = 1 ∧
    (I.baseline ≠ I.ordPart χ ∧ I.baseline ≠ I.specialSel ∧ I.baseline ≠ χ ∧
      I.ordPart χ ≠ I.specialSel ∧ I.ordPart χ ≠ χ ∧ I.specialSel ≠ χ) ∧
    (∀ c : I.Node × Bool, Even ((if c ∈ I.Tsel I.baseline then 1 else 0) +
      (if c ∈ I.Tsel (I.ordPart χ) then 1 else 0) + (if c ∈ I.Tsel I.specialSel then 1 else 0) +
      (if c ∈ I.Tsel χ then 1 else 0))) ∧
    ∀ ε : I.Node × Bool → K, IsSigning ε →
      ¬ (d (signCols (I.A K) ε) (I.P K) (I.Tsel I.baseline) =
          d (signCols (I.A K) ε) (I.P K) (I.Tsel (I.ordPart χ)) ∧
        d (signCols (I.A K) ε) (I.P K) (I.Tsel (I.ordPart χ)) =
          d (signCols (I.A K) ε) (I.P K) (I.Tsel I.specialSel) ∧
        d (signCols (I.A K) ε) (I.P K) (I.Tsel I.specialSel) =
          d (signCols (I.A K) ε) (I.P K) (I.Tsel χ)) := by
  have hd0 : (I.M K χ).det ≠ 0 := by rw [hd]; norm_num
  obtain ⟨hy, hx⟩ := negative_switches_specials χ hd
  have h0 := det_baseline (I := I) (K := K)
  have hR := det_ordPart χ hd0
  have hS := det_specialSel (I := I) (K := K)
  have hne1 : (1 : K) ≠ -1 := by norm_num
  -- `χ = T_{S ∪ R}`
  have hχSR : ∀ κ, χ κ = (I.specialSel κ || I.ordPart χ κ) := by
    intro κ
    by_cases h : I.IsSink κ
    · rcases sink_cases h with rfl | rfl <;> simp [specialSel, ordPart, h, hx, hy]
    · simp [specialSel, ordPart, h]
  refine ⟨h0, hR, hS, ?_, ?_, ?_⟩
  · -- distinctness (also `R ≠ ∅`)
    have hRS : I.ordPart χ ≠ I.specialSel := by
      intro h; have := congrFun h (.v I.y); simp [ordPart, specialSel, isSink_vy] at this
    have hRχ : I.ordPart χ ≠ χ := by
      intro h; have := congrFun h (.v I.y); simp [ordPart, isSink_vy, hy] at this
    have hSχ : I.specialSel ≠ χ := by
      intro h; rw [h] at hS; rw [hS] at hd; exact hne1 hd
    have h0R : I.baseline ≠ I.ordPart χ := by
      intro h
      apply hRχ
      funext κ
      by_cases hκ : I.IsSink κ
      · exfalso
        apply hSχ
        funext κ'
        rw [hχSR κ', ← h]
        simp [baseline]
      · have := congrFun h κ; simp [ordPart, hκ, baseline] at this ⊢
    refine ⟨h0R, ?_, ?_, hRS, hRχ, hSχ⟩
    · intro h; have := congrFun h (.v I.y); simp [baseline, specialSel, isSink_vy] at this
    · intro h; have := congrFun h (.v I.y); simp [baseline, hy] at this
  · -- even multiplicities
    rintro ⟨κ, b⟩
    simp only [mem_Tsel]
    by_cases h : I.IsSink κ
    · rcases sink_cases h with rfl | rfl <;> cases b <;>
        simp [baseline, specialSel, ordPart, isSink_vx, isSink_vy, hx, hy]
    · cases b <;> cases hχκ : χ κ <;> simp [baseline, specialSel, ordPart, h, hχκ, Nat.even_iff]
  · -- no signing
    intro ε hε ⟨e1, e2, e3⟩
    simp only [d_signCols, d_Tsel, h0, hR, hS, hd, prod_Tsel] at e1 e2 e3
    have hsq : ∀ c, ε c * ε c = 1 := fun c => by rcases hε c with h | h <;> simp [h]
    have hprod : (∏ κ, ε (κ, I.baseline κ)) * (∏ κ, ε (κ, I.ordPart χ κ)) *
        (∏ κ, ε (κ, I.specialSel κ)) * (∏ κ, ε (κ, χ κ)) = 1 := by
      simp only [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro κ _
      by_cases h : I.IsSink κ
      · rw [hχSR κ]
        simp only [baseline, specialSel, ordPart, h, decide_true, Bool.not_true, Bool.and_false,
          Bool.or_false]
        linear_combination (ε (κ, true) * ε (κ, true)) * hsq (κ, false) + hsq (κ, true)
      · rw [hχSR κ]
        simp only [baseline, specialSel, ordPart, h, decide_false, Bool.not_false, Bool.and_true,
          Bool.false_or]
        linear_combination (ε (κ, χ κ) * ε (κ, χ κ)) * hsq (κ, false) + hsq (κ, χ κ)
    set a := ∏ κ, ε (κ, I.baseline κ)
    set b := ∏ κ, ε (κ, I.ordPart χ κ)
    set c := ∏ κ, ε (κ, I.specialSel κ)
    set e := ∏ κ, ε (κ, χ κ)
    have ha : a * a = 1 := by
      simp only [a, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun _ _ => hsq _
    -- all four equal to `a`, so `a^4 = -(a b c e) = -1`
    have : (1 : K) = -1 := by
      have hb : b = a := by linear_combination -e1
      have hc : c = a := by linear_combination -e2 - e1
      have he : e = -a := by linear_combination e3 + e2 + e1
      rw [hb, hc, he] at hprod
      linear_combination (-(a * a + 1)) * ha - hprod
    exact hne1 this

/-- **Proposition (Four common bases)**: every negative tree belongs to a set of
four common bases that rules out every signing. -/
theorem four_common_bases [CharZero K] {T : Finset (I.Node × Bool)}
    (hT : IsCommonBasis (I.A K) (I.P K) T) (hneg : d (I.A K) (I.P K) T = -1) :
    ∃ F : Finset (Finset (I.Node × Bool)), F.card = 4 ∧ T ∈ F ∧
      (∀ T' ∈ F, IsCommonBasis (I.A K) (I.P K) T') ∧
      ∀ ε, IsSigning ε → ∃ T₁ ∈ F, ∃ T₂ ∈ F,
        d (signCols (I.A K) ε) (I.P K) T₁ ≠ d (signCols (I.A K) ε) (I.P K) T₂ := by
  obtain ⟨χ, rfl⟩ := I.exists_sel_of_isCommonBasis hT
  rw [d_Tsel] at hneg
  obtain ⟨h0, hR, hS, ⟨d1, d2, d3, d4, d5, d6⟩, -, hsign⟩ := four_common_bases_explicit χ hneg
  have inj := I.Tsel_injective
  refine ⟨{I.Tsel I.baseline, I.Tsel (I.ordPart χ), I.Tsel I.specialSel, I.Tsel χ}, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h => d6 (inj h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => d4 (inj h), fun h => d5 (inj h)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => d1 (inj h), fun h => d2 (inj h), fun h => d3 (inj h)⟩
  · simp
  · intro T' hT'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT'
    rcases hT' with rfl | rfl | rfl | rfl <;> rw [isCommonBasis_Tsel_iff]
    · rw [h0]; exact one_ne_zero
    · rw [hR]; exact one_ne_zero
    · rw [hS]; exact one_ne_zero
    · rw [hneg]; norm_num
  · intro ε hε
    by_contra hall
    push Not at hall
    exact hsign ε hε ⟨hall _ (by simp) _ (by simp), hall _ (by simp) _ (by simp),
      hall _ (by simp) _ (by simp)⟩

end Instance

end Pfaffian
