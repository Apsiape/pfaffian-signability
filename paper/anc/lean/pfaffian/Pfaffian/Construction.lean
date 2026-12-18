import Pfaffian.Basic
import Pfaffian.Instance
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The construction of Section 3.1

New vertices `z, c₁, c₂, p, q` and `t_e` for each arc `e` of `D`.  The vertices other than `z`
are the type `Node`; `z` is `none : Option Node`, so "delete row `z`" is automatic.

Colors: each ordinary vertex (every vertex except `z, x, y`) owns one color,
and the two special colors have tail `z`.  We index colors by `Node` as well: the special
color 1 is indexed by `v y` and special color 2 by `v x`, which is exactly the paper's row
order "rows `y, x` first, then the ordinary vertices in color order": row `n`
of `A` and row `n` of `P` correspond.  Columns are `Node × Bool`, `false` = first head,
`true` = second head, so `A = [B C]` and `P = [I I]`.

Table 1 is `Instance.head`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

/-- Vertices of the gadget other than `z`: `c₁, c₂, p, q`, the original vertices `v u`, and
the subdivision vertices `t e`. -/
inductive Node (V A : Type*)
  | c1 | c2 | p | q
  | v (u : V)
  | t (e : A)
  deriving DecidableEq, Fintype

variable {V : Type*} [DecidableEq V] [Fintype V] (I : Instance V)

namespace Instance

/-- Rows and colors of the constructed pair. -/
abbrev Node := Pfaffian.Node V I.Arc

/-- The two sinks `x, y`; as colors they index special colors 2 and 1. -/
def IsSink (n : I.Node) : Prop := n = .v I.x ∨ n = .v I.y

instance : DecidablePred I.IsSink := fun n => by unfold IsSink; infer_instance

/-- Tail of each color (`none` is `z`). -/
def tail : I.Node → Option I.Node
  | .v u => if u = I.x ∨ u = I.y then none else some (.v u)
  | n => some n

/-- Second head of a nonsink original vertex: `t_f` for its second arc `f`, or `z`. -/
def out2 (u : V) (hx : u ≠ I.x) (hy : u ≠ I.y) : Option I.Node :=
  match hh : I.h2 u with
  | some w => some (.t (I.arc2 u w hx hy hh))
  | none => none

/-- **Table 1**: `head κ false` is the first head and `head κ true` the second
head of color `κ` (`none` is `z`). -/
def head : I.Node → Bool → Option I.Node
  | .c1, b => if b then some .p else some (.v I.y)
  | .c2, b => if b then some .q else some (.v I.x)
  | .p, b => if b then some (.v I.a) else none
  | .q, b => if b then some (.v I.b) else none
  | .t e, b => if b then some (.v e.1.2) else none
  | .v u, b =>
    if hy : u = I.y then (if b then some .c1 else some (.v I.y))
    else if hx : u = I.x then (if b then some .c2 else some (.v I.x))
    else if b then I.out2 u hx hy else some (.t (I.arc1 u hx hy))

/-- The reduced directed incidence matrix `A = [B C]`: `+1` at the tail, `-1` at the head,
row `z` deleted. -/
def A (K : Type*) [Field K] : Matrix I.Node (I.Node × Bool) K :=
  Matrix.of fun n c => (if I.tail c.1 = some n then 1 else 0) -
    (if I.head c.1 c.2 = some n then 1 else 0)

/-- `P = [I_r I_r]`. -/
def P (K : Type*) [Field K] : Matrix I.Node (I.Node × Bool) K :=
  Matrix.of fun n c => if c.1 = n then 1 else 0

/-- First choices `B` (the baseline). -/
def B (K : Type*) [Field K] : Matrix I.Node I.Node K := fun n κ => I.A K n (κ, false)

/-- Second choices `C`. -/
def C (K : Type*) [Field K] : Matrix I.Node I.Node K := fun n κ => I.A K n (κ, true)

/-- The column order `[B C]` of Section 3.1. -/
def blockCols : I.Node ⊕ I.Node → I.Node × Bool := fun s => s.elim (·, false) (·, true)

theorem A_blocks (K : Type*) [Field K] :
    (I.A K).submatrix id I.blockCols = Matrix.fromCols (I.B K) (I.C K) := by
  ext n (κ | κ) <;> rfl

theorem P_blocks (K : Type*) [Field K] :
    (I.P K).submatrix id I.blockCols = Matrix.fromCols (1 : Matrix I.Node I.Node K) 1 := by
  ext n (κ | κ) <;> simp [P, blockCols, Matrix.one_apply, eq_comm, Matrix.fromCols]

/-! ### Selections (one arc per color) -/

/-- The selection choosing arc `χ κ` of color `κ`. -/
def sel (χ : I.Node → Bool) : I.Node → I.Node × Bool := fun κ => (κ, χ κ)

/-- The column set `T` of a selection. -/
def Tsel (χ : I.Node → Bool) : Finset (I.Node × Bool) := Finset.univ.image (I.sel χ)

/-- The head chosen at color `κ`. -/
def next (χ : I.Node → Bool) (κ : I.Node) : Option I.Node := I.head κ (χ κ)

/-- The incidence matrix of the selected arcs, columns in color order. -/
def M (K : Type*) [Field K] (χ : I.Node → Bool) : Matrix I.Node I.Node K :=
  Matrix.of fun n κ => (if I.tail κ = some n then 1 else 0) -
    (if I.next χ κ = some n then 1 else 0)

theorem sel_injective (χ : I.Node → Bool) : Function.Injective (I.sel χ) := by
  intro a b h; exact congrArg Prod.fst h

theorem mem_Tsel (χ : I.Node → Bool) (c : I.Node × Bool) : c ∈ I.Tsel χ ↔ c.2 = χ c.1 := by
  simp only [Tsel, sel, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨κ, rfl⟩; rfl
  · intro h; exact ⟨c.1, Prod.ext rfl h.symm⟩

theorem Tsel_injective : Function.Injective I.Tsel := by
  intro χ χ' h
  funext κ
  have : (κ, χ κ) ∈ I.Tsel χ' := by rw [← h, mem_Tsel]
  rw [mem_Tsel] at this
  exact this

theorem card_Tsel (χ : I.Node → Bool) : (I.Tsel χ).card = Fintype.card I.Node := by
  rw [Tsel, Finset.card_image_of_injective _ (I.sel_injective χ), Finset.card_univ]

/-- In color order the selected `P`-matrix is the identity, so
`d(T) = det A[T]`. -/
theorem d_Tsel (K : Type*) [Field K] (χ : I.Node → Bool) :
    d (I.A K) (I.P K) (I.Tsel χ) = (I.M K χ).det := by
  rw [d_eq_dSel (I.A K) (I.P K) (T := I.Tsel χ) (I.sel_injective χ) rfl, dSel]
  have hP : (I.P K).submatrix id (I.sel χ) = 1 := by
    ext n κ; simp [P, sel, Matrix.one_apply, eq_comm]
  have hA : (I.A K).submatrix id (I.sel χ) = I.M K χ := by
    ext n κ; rfl
  rw [hP, hA, det_one, mul_one]

/-- A basis of `P` contains one arc of every color: every common basis is the
column set of a selection. -/
theorem exists_sel_of_isCommonBasis {K : Type*} [Field K] {T : Finset (I.Node × Bool)}
    (hT : IsCommonBasis (I.A K) (I.P K) T) : ∃ χ, T = I.Tsel χ := by
  obtain ⟨hcard, hd⟩ := hT
  set τ : I.Node → I.Node × Bool := fun i => (colEquiv T hcard i : I.Node × Bool)
  have hτinj : Function.Injective τ := by
    intro i j h
    exact (colEquiv T hcard).injective (Subtype.ext h)
  have hτT : ∀ c, c ∈ T ↔ ∃ i, τ i = c := by
    intro c
    constructor
    · intro hc
      exact ⟨(colEquiv T hcard).symm ⟨c, hc⟩, by simp [τ]⟩
    · rintro ⟨i, rfl⟩; exact (colEquiv T hcard i).2
  have hd' : dSel (I.A K) (I.P K) τ ≠ 0 := by
    rw [← d_eq_dSel _ _ hτinj]
    · exact hd
    · ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact (hτT c).symm
  have hfst : Function.Injective (fun i => (τ i).1) := by
    intro i j hij
    by_contra hne
    apply hd'
    rw [dSel]
    apply mul_eq_zero_of_right
    apply det_zero_of_column_eq hne
    intro n
    simp only [submatrix_apply, id, P, of_apply]
    simp only at hij
    rw [hij]
  have hbij : Function.Bijective (fun i => (τ i).1) := Finite.injective_iff_bijective.mp hfst
  let e := Equiv.ofBijective _ hbij
  refine ⟨fun κ => (τ (e.symm κ)).2, ?_⟩
  ext c
  rw [hτT, mem_Tsel]
  constructor
  · rintro ⟨i, rfl⟩
    have : e.symm (τ i).1 = i := by
      apply e.injective; simp [e]
    simp [this]
  · intro hc
    refine ⟨e.symm c.1, ?_⟩
    have h1 : (τ (e.symm c.1)).1 = c.1 := e.apply_symm_apply c.1
    exact Prod.ext h1 hc.symm

/-- The common bases are exactly the selections whose determinant is nonzero. -/
theorem isCommonBasis_Tsel_iff (K : Type*) [Field K] (χ : I.Node → Bool) :
    IsCommonBasis (I.A K) (I.P K) (I.Tsel χ) ↔ (I.M K χ).det ≠ 0 := by
  rw [IsCommonBasis, d_Tsel, and_iff_right (I.card_Tsel χ)]

/-! ### Size facts -/

/-- The gadget has `r = |V| + |arcs| + 4` rows (colors) on `r + 1` vertices. -/
theorem card_node : Fintype.card I.Node = Fintype.card V + Fintype.card I.Arc + 4 := by
  let e : I.Node ≃ (Fin 4 ⊕ V) ⊕ I.Arc :=
    { toFun := fun n => match n with
        | .c1 => .inl (.inl 0) | .c2 => .inl (.inl 1) | .p => .inl (.inl 2)
        | .q => .inl (.inl 3) | .v u => .inl (.inr u) | .t e => .inr e
      invFun := fun s => match s with
        | .inl (.inl i) => if i = 0 then .c1 else if i = 1 then .c2 else if i = 2 then .p else .q
        | .inl (.inr u) => .v u
        | .inr e => .t e
      left_inv := by intro n; cases n <;> simp
      right_inv := by
        intro s
        rcases s with (i | u) | e
        · fin_cases i <;> simp
        · rfl
        · rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
  ring

/-- Every entry of `A` is `0`, `1` or `-1`. -/
theorem A_entries (K : Type*) [Field K] (n : I.Node) (c : I.Node × Bool) :
    I.A K n c = 0 ∨ I.A K n c = 1 ∨ I.A K n c = -1 := by
  simp only [A, of_apply]
  split_ifs <;> simp

/-- Every entry of `P` is `0` or `1`. -/
theorem P_entries (K : Type*) [Field K] (n : I.Node) (c : I.Node × Bool) :
    I.P K n c = 0 ∨ I.P K n c = 1 := by
  simp only [P, of_apply]
  split_ifs <;> simp

/-- The gadget has no loops: tail and head of every arc differ. -/
theorem tail_ne_head (κ : I.Node) (b : Bool) : I.tail κ ≠ I.head κ b := by
  cases κ with
  | c1 => cases b <;> simp [tail, head]
  | c2 => cases b <;> simp [tail, head]
  | p => cases b <;> simp [tail, head]
  | q => cases b <;> simp [tail, head]
  | t e => cases b <;> simp [tail, head]
  | v u =>
    by_cases hy : u = I.y
    · subst hy; cases b <;> simp [tail, head, I.hxy.symm]
    · by_cases hx : u = I.x
      · subst hx; cases b <;> simp [tail, head, hy]
      · cases b
        · simp [tail, head, hx, hy]
        · simp only [tail, head, hx, hy, or_self, ite_false, dite_false, ite_true]
          unfold out2
          split <;> simp

end Instance

end Pfaffian
