import IPRADerivations.Combinatorics.ParabolicFlags
import IPRADerivations.Foundations.BoundedInverse
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics

/-! # Two-Flag Contingency Bijections and Squarefree Matching Uniqueness in iPRA

General finite-combinatorial theory of `r × c` two-flag contingency arrays `a_{i, j}`
(`single_place_packets.md`, §"Squarefree labels by pairs of flags", lines 175–194 & item 5),
formalized in iPRA with zero `GRH/` imports:

1. **Row/column marginals and double-sum Fubini conservation (`contingency_fubini`)**:
   For any contingency array `cellVal A i j x := inst2 A j (pairT i x)` of dimensions `r × c`,
   `totalByRows A r c x ≐ totalByCols A r c x` (`∑_{i < r} ∑_{j < c} a_{i, j} ≐ ∑_{j < c} ∑_{i < r} a_{i, j}`).
2. **Unsplit two-flag matching bijection and step-count equality (`unsplit_row_col_roundtrip`,
   `unsplit_col_row_roundtrip`, `unsplit_two_flag_bijection`)**:
   When every row `i < r` has positive dimension `rowSum A c i x ≥ 1` and zero off-diagonal area
   `rowOffDiag A c i x ≐ 0`, and every column `j < c` has `colSum A r j x ≥ 1` and
   `colOffDiag A r j x ≐ 0` (the non-vanishing locus after strict-block cancellation),
   `rowMatch A c i x` and `colMatch A r j x` form mutually left-inverse bijections between `[0, r)`
   and `[0, c)`, forcing `r ≐ c` (`bounded_bijection_card_eq`) and matching step sizes
   `rowSum A c i x ≐ cellVal A i (rowMatch A c i x) x ≐ colSum A r (rowMatch A c i x) x`.
3. **Squarefree irreducible label matching uniqueness (`squarefree_matching_unique`,
   `squarefree_self_matching_id`, `unsplit_contingency_unique_of_squarefree`)**:
   When the target step labels `L₂(·, z₂)` are distinct (`boundedInjective L₂ c z₂`, corresponding
   to squarefree polynomial labels), at most one matching `f : [0, r) → [0, c)` satisfies
   `L₁(i) = L₂(f(i))`; on the diagonal `(L, z) = (L, z)` every contributing array is the diagonal
   identity matching `a_{i, j} = n_i δ_{i, j}`, and for any two orders of compatible squarefree
   factor lists with prescribed row step sizes, at most one unsplit contingency array exists.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Combinatorics.TwoFlagMatching

open_ipra
open LeanProofs.IPRA.Combinatorics.ParabolicFlags
  (vecSum vecSqBody vecSqSum vecOffDiagBody vecOffDiag firstNonemptyCell
   unique_nonempty_cell_of_unsplit)
open LeanProofs.IPRA.Foundations.BoundedInverse
  (boundedInto subst_boundedInto bounded_into_at
   boundedInjective subst_boundedInjective bounded_injective_at
   boundedLeftInv subst_boundedLeftInv bounded_left_inv_at
   bounded_bijection_card_eq)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem absurd_one_zero {m : ℕ} {Δ : List (Fm PTm m)} (φ : Fm PTm m)
    (h : Δ ⊢[PRAAx] (one : PTm m) ≐ zero) : Δ ⊢[PRAAx] φ :=
  .botE φ (succ_ne_zero (a := zero) h)

private theorem congrPair {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_congr (pairT (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_pairT]

/-! ## Section 1: Contingency Array Marginals and Double-Sum Fubini Conservation -/

/-- Cell `(i, j)` of a contingency array `A` with parameter `x`: `a_{i, j} = A(j, ⟨i, x⟩)`. -/
def cellVal (A : PTm 2) (i j x : PTm n) : PTm n := inst2 A j (pairT i x)

ipra_subst cellVal [subst_inst2, subst_pairT]

/-- Transposed `PTm 2` body `(i, ⟨j, x⟩) ↦ A(j, ⟨i, x⟩)` for column operations. -/
def transposeCell (A : PTm 2) : PTm 2 :=
  inst2 A (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem transposeCell_at (A : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (transposeCell A) i (pairT j x) ≐ cellVal A i j x := by
  let p := pairT j x
  have hj : Γ ⊢[PRAAx] fstT p ≐ j := fst_pair j x
  have hx : Γ ⊢[PRAAx] sndT p ≐ x := snd_pair j x
  unfold transposeCell cellVal
  rw [inst2]
  simp only [subst_inst2, subst_fstT, subst_sndT, subst_pairT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 A hj (congrPair (.eqRefl i) hx)

/-- Row `i` total dimension `∑_{j < c} a_{i, j}`. -/
def rowSum (A : PTm 2) (c i x : PTm n) : PTm n := vecSum A c (pairT i x)

ipra_subst rowSum [vecSum, subst_ap2, subst_pairT]

/-- Row `i` squared cell sum `∑_{j < c} a_{i, j}²`. -/
def rowSqSum (A : PTm 2) (c i x : PTm n) : PTm n := vecSqSum A c (pairT i x)

ipra_subst rowSqSum [vecSqSum, subst_ap2, subst_pairT]

/-- Row `i` strict upper off-diagonal area `∑_{j₁ < j₂ < c} a_{i, j₁} a_{i, j₂}`. -/
def rowOffDiag (A : PTm 2) (c i x : PTm n) : PTm n := vecOffDiag A c (pairT i x)

ipra_subst rowOffDiag [vecOffDiag, subst_ap2, subst_pairT]

/-- Least nonempty column `< c` in row `i`. -/
def rowMatch (A : PTm 2) (c i x : PTm n) : PTm n := firstNonemptyCell A c (pairT i x)

ipra_subst rowMatch [firstNonemptyCell, wit, Search.mu, subst_ap2, subst_pairT]

/-- Column `j` total dimension `∑_{i < r} a_{i, j}`. -/
def colSum (A : PTm 2) (r j x : PTm n) : PTm n := vecSum (transposeCell A) r (pairT j x)

ipra_subst colSum [vecSum, subst_ap2, subst_pairT]

/-- Column `j` squared cell sum `∑_{i < r} a_{i, j}²`. -/
def colSqSum (A : PTm 2) (r j x : PTm n) : PTm n := vecSqSum (transposeCell A) r (pairT j x)

ipra_subst colSqSum [vecSqSum, subst_ap2, subst_pairT]

/-- Column `j` strict upper off-diagonal area `∑_{i₁ < i₂ < r} a_{i₁, j} a_{i₂, j}`. -/
def colOffDiag (A : PTm 2) (r j x : PTm n) : PTm n := vecOffDiag (transposeCell A) r (pairT j x)

ipra_subst colOffDiag [vecOffDiag, subst_ap2, subst_pairT]

/-- Least nonempty row `< r` in column `j`. -/
def colMatch (A : PTm 2) (r j x : PTm n) : PTm n :=
  firstNonemptyCell (transposeCell A) r (pairT j x)

ipra_subst colMatch [firstNonemptyCell, wit, Search.mu, subst_ap2, subst_pairT]

theorem cellVal_congr (A : PTm 2) {i₁ i₂ j₁ j₂ x₁ x₂ : PTm n}
    (hi : Γ ⊢[PRAAx] i₁ ≐ i₂) (hj : Γ ⊢[PRAAx] j₁ ≐ j₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) :
    Γ ⊢[PRAAx] cellVal A i₁ j₁ x₁ ≐ cellVal A i₂ j₂ x₂ :=
  congrInst2 A hj (congrPair hi hx)

theorem rowSum_congr (A : PTm 2) {c₁ c₂ i₁ i₂ x₁ x₂ : PTm n}
    (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) (hi : Γ ⊢[PRAAx] i₁ ≐ i₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) :
    Γ ⊢[PRAAx] rowSum A c₁ i₁ x₁ ≐ rowSum A c₂ i₂ x₂ :=
  congrAp2 (sumF A) hc (congrPair hi hx)

theorem colSum_congr (A : PTm 2) {r₁ r₂ j₁ j₂ x₁ x₂ : PTm n}
    (hr : Γ ⊢[PRAAx] r₁ ≐ r₂) (hj : Γ ⊢[PRAAx] j₁ ≐ j₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) :
    Γ ⊢[PRAAx] colSum A r₁ j₁ x₁ ≐ colSum A r₂ j₂ x₂ :=
  congrAp2 (sumF (transposeCell A)) hr (congrPair hj hx)

theorem rowMatch_congr (A : PTm 2) {c₁ c₂ i₁ i₂ x₁ x₂ : PTm n}
    (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) (hi : Γ ⊢[PRAAx] i₁ ≐ i₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) :
    Γ ⊢[PRAAx] rowMatch A c₁ i₁ x₁ ≐ rowMatch A c₂ i₂ x₂ :=
  congrAp2 _ hc (congrPair hi hx)

theorem colMatch_congr (A : PTm 2) {r₁ r₂ j₁ j₂ x₁ x₂ : PTm n}
    (hr : Γ ⊢[PRAAx] r₁ ≐ r₂) (hj : Γ ⊢[PRAAx] j₁ ≐ j₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) :
    Γ ⊢[PRAAx] colMatch A r₁ j₁ x₁ ≐ colMatch A r₂ j₂ x₂ :=
  congrAp2 _ hr (congrPair hj hx)

/-- `PTm 2` body `(i, ⟨c, x⟩) ↦ rowSum A c i x`. -/
def rowSumBody (A : PTm 2) : PTm 2 :=
  vecSum A (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

/-- `PTm 2` body `(j, ⟨r, x⟩) ↦ colSum A r j x`. -/
def colSumBody (A : PTm 2) : PTm 2 :=
  vecSum (transposeCell A) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem rowSumBody_at (A : PTm 2) (i c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowSumBody A) i (pairT c x) ≐ rowSum A c i x := by
  ipra_eval [rowSumBody, rowSum, vecSum]

theorem colSumBody_at (A : PTm 2) (j r x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colSumBody A) j (pairT r x) ≐ colSum A r j x := by
  ipra_eval [colSumBody, colSum, vecSum]

/-- Total dimension summed row-by-row: `∑_{i < r} ∑_{j < c} a_{i, j}`. -/
def totalByRows (A : PTm 2) (r c x : PTm n) : PTm n :=
  ap2 (sumF (rowSumBody A)) r (pairT c x)

ipra_subst totalByRows [subst_ap2, subst_pairT]

/-- Total dimension summed column-by-column: `∑_{j < c} ∑_{i < r} a_{i, j}`. -/
def totalByCols (A : PTm 2) (r c x : PTm n) : PTm n :=
  ap2 (sumF (colSumBody A)) c (pairT r x)

ipra_subst totalByCols [subst_ap2, subst_pairT]

/-- **Double-Sum Fubini Conservation for Contingency Arrays**:
`∑_{i < r} rowSum A c i x ≐ ∑_{j < c} colSum A r j x`. -/
theorem contingency_fubini (A : PTm 2) (r c x : PTm n) :
    Γ ⊢[PRAAx] totalByRows A r c x ≐ totalByCols A r c x := by
  ipra_induct r using [subst_totalByRows, subst_totalByCols]
  · have hrows0 : Γ ⊢[PRAAx] totalByRows A zero c x ≐ zero :=
      sum_zero (rowSumBody A) (pairT c x)
    have hcols0 : Γ ⊢[PRAAx] totalByCols A zero c x ≐ zero := by
      refine (SumTactics.sum_const_of (colSumBody A) c zero (pairT zero x) ?_).eqTrans (mul_zero c)
      ipra_enter [_hj] using [subst_inst2, subst_pairT]
      ipra_scope j sh Δ shifting [x]
      exact (colSumBody_at A j zero x').eqTrans (sum_zero (transposeCell A) (pairT j x'))
    exact hrows0.eqTrans hcols0.eqSymm
  · ipra_step [ih] using [subst_totalByRows, subst_totalByCols]
    ipra_scope r₀ sh Δ shifting [c, x]
    have hL : Δ ⊢[PRAAx] totalByRows A (succ r₀) c' x' ≐
        totalByRows A r₀ c' x' + rowSum A c' r₀ x' :=
      (sum_succ (rowSumBody A) r₀ (pairT c' x')).eqTrans
        (congrAdd (.eqRefl _) (rowSumBody_at A r₀ c' x'))
    have hR : Δ ⊢[PRAAx] totalByCols A (succ r₀) c' x' ≐
        totalByCols A r₀ c' x' + rowSum A c' r₀ x' := by
      refine (sum_congr_bounded (colSumBody A) (PairedSum.mixB (colSumBody A) A)
        (pairT (succ r₀) x') (pairT (pairT r₀ x') (pairT r₀ x')) c' ?_).eqTrans
        (PairedSum.sum_mix (colSumBody A) A c' (pairT r₀ x') (pairT r₀ x'))
      ipra_enter [_hj] using [subst_inst2, subst_pairT]
      ipra_scope j sh₂ Δ₂ shifting [r₀, x']
      have hstep : Δ₂ ⊢[PRAAx] inst2 (colSumBody A) j (pairT (succ r₀') x'') ≐
          inst2 (colSumBody A) j (pairT r₀' x'') + inst2 A j (pairT r₀' x'') :=
        (colSumBody_at A j (succ r₀') x'').eqTrans
          ((sum_succ (transposeCell A) r₀' (pairT j x'')).eqTrans
            (congrAdd (colSumBody_at A j r₀' x'').eqSymm (transposeCell_at A r₀' j x'')))
      exact hstep.eqTrans
        (PairedSum.mix_at (colSumBody A) A j (pairT r₀' x'') (pairT r₀' x'')).eqSymm
    exact hL.eqTrans ((congrAdd ih (.eqRefl _)).eqTrans hR.eqSymm)

/-! ## Section 2: Unsplit Two-Flag Bijection and Equal Step Counts -/

/-- `PTm 2` body `(i, ⟨c, x⟩) ↦ rowMatch A c i x`. -/
def rowMatchBody (A : PTm 2) : PTm 2 :=
  firstNonemptyCell A (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

/-- `PTm 2` body `(j, ⟨r, x⟩) ↦ colMatch A r j x`. -/
def colMatchBody (A : PTm 2) : PTm 2 :=
  firstNonemptyCell (transposeCell A) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem inst2_rowMatchBody (A : PTm 2) (i c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowMatchBody A) i (pairT c x) ≐ rowMatch A c i x := by
  ipra_eval [rowMatchBody, rowMatch, firstNonemptyCell, wit, Search.mu]

theorem inst2_colMatchBody (A : PTm 2) (j r x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colMatchBody A) j (pairT r x) ≐ colMatch A r j x := by
  ipra_eval [colMatchBody, colMatch, firstNonemptyCell, wit, Search.mu]

/-- Every row `i < r` has positive total dimension `rowSum ≥ 1` and zero off-diagonal block area
`rowOffDiag ≐ 0`. -/
def unsplitRows (A : PTm 2) (r c x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    le one (rowSum A (Syn.shift c) (var 0) (Syn.shift x)) ⋏
    rowOffDiag A (Syn.shift c) (var 0) (Syn.shift x) ≐ zero)

ipra_subst unsplitRows [subst_rowSum, subst_rowOffDiag, Syn.subst_shift, Syn.shift_subst]

/-- Every column `j < c` has positive total dimension `colSum ≥ 1` and zero off-diagonal block area
`colOffDiag ≐ 0`. -/
def unsplitCols (A : PTm 2) (r c x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶
    le one (colSum A (Syn.shift r) (var 0) (Syn.shift x)) ⋏
    colOffDiag A (Syn.shift r) (var 0) (Syn.shift x) ≐ zero)

ipra_subst unsplitCols [subst_colSum, subst_colOffDiag, Syn.subst_shift, Syn.shift_subst]

theorem unsplitRows_at (A : PTm 2) {r c x i : PTm n}
    (h : Γ ⊢[PRAAx] unsplitRows A r c x) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] le one (rowSum A c i x) ⋏ (rowOffDiag A c i x ≐ zero) := by
  have h0 : Γ ⊢[PRAAx] lt i r ⟶ le one (rowSum A c i x) ⋏ (rowOffDiag A c i x ≐ zero) := by
    simpa only [unsplitRows, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt,
      subst_le, subst_rowSum, subst_rowOffDiag, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact h0.impE hi

theorem unsplitCols_at (A : PTm 2) {r c x j : PTm n}
    (h : Γ ⊢[PRAAx] unsplitCols A r c x) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] le one (colSum A r j x) ⋏ (colOffDiag A r j x ≐ zero) := by
  have h0 : Γ ⊢[PRAAx] lt j c ⟶ le one (colSum A r j x) ⋏ (colOffDiag A r j x ≐ zero) := by
    simpa only [unsplitCols, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt,
      subst_le, subst_colSum, subst_colOffDiag, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE j
  exact h0.impE hj

/-- Pointwise row-to-column round-trip and dimension conservation for an unsplit contingency array:
for every `i < r`, `j₀ = rowMatch A c i x` satisfies `j₀ < c`, `colMatch A r j₀ x ≐ i`,
`cellVal A i j₀ x ≐ rowSum A c i x`, `rowSum A c i x ≐ colSum A r j₀ x`, and every `j < c`
with `j ≠ j₀` satisfies `cellVal A i j x ≐ zero`. -/
theorem unsplit_row_col_roundtrip (A : PTm 2) {r c x i : PTm n}
    (hrows : Γ ⊢[PRAAx] unsplitRows A r c x)
    (hcols : Γ ⊢[PRAAx] unsplitCols A r c x)
    (hi : Γ ⊢[PRAAx] lt i r) :
    let j₀ := rowMatch A c i x
    Γ ⊢[PRAAx]
      lt j₀ c ⋏
      (colMatch A r j₀ x ≐ i) ⋏
      (cellVal A i j₀ x ≐ rowSum A c i x) ⋏
      (rowSum A c i x ≐ colSum A r j₀ x) ⋏
      Fm.all (lt (var 0) (Syn.shift c) ⟶
        neg (var 0 ≐ Syn.shift j₀) ⟶
        cellVal A (Syn.shift i) (var 0) (Syn.shift x) ≐ zero) := by
  intro j₀
  have hri := unsplitRows_at A hrows hi
  have huniq_row := unique_nonempty_cell_of_unsplit A hri.andE₁ hri.andE₂
  have hj₀_lt : Γ ⊢[PRAAx] lt j₀ c := huniq_row.andE₁
  have hcell_row : Γ ⊢[PRAAx] cellVal A i j₀ x ≐ rowSum A c i x := huniq_row.andE₂.andE₁
  have hother_row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift c) ⟶
      neg (var 0 ≐ Syn.shift j₀) ⟶
      cellVal A (Syn.shift i) (var 0) (Syn.shift x) ≐ zero) := by
    simpa only [j₀, rowMatch, cellVal, Syn.shift, subst_pairT] using huniq_row.andE₂.andE₂
  have hcell_pos : Γ ⊢[PRAAx] le one (cellVal A i j₀ x) :=
    le_congr (.eqRefl one) hcell_row.eqSymm hri.andE₁
  have hcj₀ := unsplitCols_at A hcols hj₀_lt
  have huniq_col := unique_nonempty_cell_of_unsplit (transposeCell A) hcj₀.andE₁ hcj₀.andE₂
  let i₀ := colMatch A r j₀ x
  have hcell_col : Γ ⊢[PRAAx] cellVal A i₀ j₀ x ≐ colSum A r j₀ x :=
    (transposeCell_at A i₀ j₀ x).eqSymm.eqTrans huniq_col.andE₂.andE₁
  have hother_i : Γ ⊢[PRAAx] lt i r ⟶ neg (i ≐ i₀) ⟶
      inst2 (transposeCell A) i (pairT j₀ x) ≐ zero := by
    simpa only [i₀, colMatch, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_neg, subst_inst2, subst_pairT,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      huniq_col.andE₂.andE₂.allE i
  have hi₀_eq : Γ ⊢[PRAAx] i₀ ≐ i := by
    ipra_cases (eq_or_ne i i₀) as [heq, hne] with [hi, hcell_pos, hother_i]
    · exact heq.eqSymm
    · have hz : _ ⊢[PRAAx] cellVal A i j₀ x ≐ zero :=
        (transposeCell_at A i j₀ x).eqSymm.eqTrans ((hother_i.impE hi).impE hne)
      exact absurd_one_zero _ (le_antisymm (le_congr (.eqRefl one) hz hcell_pos) (zero_le one))
  have hrow_eq_col : Γ ⊢[PRAAx] rowSum A c i x ≐ colSum A r j₀ x :=
    hcell_row.eqSymm.eqTrans
      ((cellVal_congr A hi₀_eq.eqSymm (.eqRefl j₀) (.eqRefl x)).eqTrans hcell_col)
  exact .andI hj₀_lt (.andI hi₀_eq (.andI hcell_row (.andI hrow_eq_col hother_row)))

/-- Pointwise column-to-row round-trip and dimension conservation for an unsplit contingency array:
for every `j < c`, `i₀ = colMatch A r j x` satisfies `i₀ < r`, `rowMatch A c i₀ x ≐ j`,
`cellVal A i₀ j x ≐ colSum A r j x`, and `colSum A r j x ≐ rowSum A c i₀ x`. -/
theorem unsplit_col_row_roundtrip (A : PTm 2) {r c x j : PTm n}
    (hrows : Γ ⊢[PRAAx] unsplitRows A r c x)
    (hcols : Γ ⊢[PRAAx] unsplitCols A r c x)
    (hj : Γ ⊢[PRAAx] lt j c) :
    let i₀ := colMatch A r j x
    Γ ⊢[PRAAx]
      lt i₀ r ⋏
      (rowMatch A c i₀ x ≐ j) ⋏
      (cellVal A i₀ j x ≐ colSum A r j x) ⋏
      (colSum A r j x ≐ rowSum A c i₀ x) := by
  intro i₀
  have hcj := unsplitCols_at A hcols hj
  have huniq_col := unique_nonempty_cell_of_unsplit (transposeCell A) hcj.andE₁ hcj.andE₂
  have hi₀_lt : Γ ⊢[PRAAx] lt i₀ r := huniq_col.andE₁
  have hcell_col : Γ ⊢[PRAAx] cellVal A i₀ j x ≐ colSum A r j x :=
    (transposeCell_at A i₀ j x).eqSymm.eqTrans huniq_col.andE₂.andE₁
  have hcell_pos : Γ ⊢[PRAAx] le one (cellVal A i₀ j x) :=
    le_congr (.eqRefl one) hcell_col.eqSymm hcj.andE₁
  have hrt := unsplit_row_col_roundtrip A hrows hcols hi₀_lt
  let j₀ := rowMatch A c i₀ x
  have hother_j : Γ ⊢[PRAAx] lt j c ⟶ neg (j ≐ j₀) ⟶ cellVal A i₀ j x ≐ zero := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_neg, subst_cellVal,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      hrt.andE₂.andE₂.andE₂.andE₂.allE j
  have hj₀_eq : Γ ⊢[PRAAx] j₀ ≐ j := by
    ipra_cases (eq_or_ne j j₀) as [heq, hne] with [hj, hcell_pos, hother_j]
    · exact heq.eqSymm
    · have hz : _ ⊢[PRAAx] cellVal A i₀ j x ≐ zero := (hother_j.impE hj).impE hne
      exact absurd_one_zero _ (le_antisymm (le_congr (.eqRefl one) hz hcell_pos) (zero_le one))
  have hcol_eq_row : Γ ⊢[PRAAx] colSum A r j x ≐ rowSum A c i₀ x :=
    hcell_col.eqSymm.eqTrans
      ((cellVal_congr A (.eqRefl i₀) hj₀_eq.eqSymm (.eqRefl x)).eqTrans hrt.andE₂.andE₂.andE₁)
  exact .andI hi₀_lt (.andI hj₀_eq (.andI hcell_col hcol_eq_row))

/-- **Unsplit Two-Flag Bijection Theorem (`single_place_packets.md`, line 187)**:
Every unsplit `r × c` contingency array induces mutually left-inverse bounded bijections
`rowMatchBody A` and `colMatchBody A` between `[0, r)` and `[0, c)`, forcing equal flag lengths
`r ≐ c` and matching row/column step dimensions at every `i < r`. -/
theorem unsplit_two_flag_bijection (A : PTm 2) (r c x : PTm n)
    (hrows : Γ ⊢[PRAAx] unsplitRows A r c x)
    (hcols : Γ ⊢[PRAAx] unsplitCols A r c x) :
    let px := pairT c x
    let py := pairT r x
    Γ ⊢[PRAAx]
      (r ≐ c) ⋏
      boundedInto (rowMatchBody A) r c px ⋏
      boundedInto (colMatchBody A) c r py ⋏
      boundedLeftInv (rowMatchBody A) (colMatchBody A) r px py ⋏
      boundedLeftInv (colMatchBody A) (rowMatchBody A) c py px ⋏
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        rowSum A (Syn.shift c) (var 0) (Syn.shift x) ≐
          colSum A (Syn.shift r) (rowMatch A (Syn.shift c) (var 0) (Syn.shift x)) (Syn.shift x)) := by
  intro px py
  have hinto_f : Γ ⊢[PRAAx] boundedInto (rowMatchBody A) r c px := by
    unfold boundedInto
    dsimp only [px]
    ipra_enter [hi] with [hrows, hcols] using
      [subst_inst2, subst_pairT, subst_unsplitRows, subst_unsplitCols]
    ipra_scope i sh Δ shifting [r, c, x]
    have hrt := unsplit_row_col_roundtrip A hrows hcols hi
    exact lt_congr (inst2_rowMatchBody A i c' x').eqSymm (.eqRefl c') hrt.andE₁
  have hinto_g : Γ ⊢[PRAAx] boundedInto (colMatchBody A) c r py := by
    unfold boundedInto
    dsimp only [py]
    ipra_enter [hj] with [hrows, hcols] using
      [subst_inst2, subst_pairT, subst_unsplitRows, subst_unsplitCols]
    ipra_scope j sh Δ shifting [r, c, x]
    have hrt := unsplit_col_row_roundtrip A hrows hcols hj
    exact lt_congr (inst2_colMatchBody A j r' x').eqSymm (.eqRefl r') hrt.andE₁
  have hleft_fg : Γ ⊢[PRAAx] boundedLeftInv (rowMatchBody A) (colMatchBody A) r px py := by
    unfold boundedLeftInv
    dsimp only [px, py]
    ipra_enter [hi] with [hrows, hcols] using
      [subst_inst2, subst_pairT, subst_unsplitRows, subst_unsplitCols]
    ipra_scope i sh Δ shifting [r, c, x]
    have hrt := unsplit_row_col_roundtrip A hrows hcols hi
    exact (congrInst2 (colMatchBody A) (inst2_rowMatchBody A i c' x') (.eqRefl (pairT r' x'))).eqTrans
      ((inst2_colMatchBody A (rowMatch A c' i x') r' x').eqTrans hrt.andE₂.andE₁)
  have hleft_gf : Γ ⊢[PRAAx] boundedLeftInv (colMatchBody A) (rowMatchBody A) c py px := by
    unfold boundedLeftInv
    dsimp only [px, py]
    ipra_enter [hj] with [hrows, hcols] using
      [subst_inst2, subst_pairT, subst_unsplitRows, subst_unsplitCols]
    ipra_scope j sh Δ shifting [r, c, x]
    have hrt := unsplit_col_row_roundtrip A hrows hcols hj
    exact (congrInst2 (rowMatchBody A) (inst2_colMatchBody A j r' x') (.eqRefl (pairT c' x'))).eqTrans
      ((inst2_rowMatchBody A (colMatch A r' j x') c' x').eqTrans hrt.andE₂.andE₁)
  have hrc : Γ ⊢[PRAAx] r ≐ c :=
    bounded_bijection_card_eq (rowMatchBody A) (colMatchBody A) r c px py
      hinto_f hinto_g hleft_fg hleft_gf
  have hdims : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      rowSum A (Syn.shift c) (var 0) (Syn.shift x) ≐
        colSum A (Syn.shift r) (rowMatch A (Syn.shift c) (var 0) (Syn.shift x)) (Syn.shift x)) := by
    ipra_enter [hi] with [hrows, hcols] using
      [subst_rowSum, subst_colSum, subst_rowMatch, subst_unsplitRows, subst_unsplitCols]
    ipra_scope i sh Δ shifting [r, c, x]
    exact (unsplit_row_col_roundtrip A hrows hcols hi).andE₂.andE₂.andE₂.andE₁
  exact .andI hrc (.andI hinto_f (.andI hinto_g (.andI hleft_fg (.andI hleft_gf hdims))))

/-! ## Section 3: Squarefree Label Compatibility and Uniqueness of Contingency Arrays -/

/-- `f(·, z_f)` matches step labels `L₁(i, z₁)` to `L₂(f(i, z_f), z₂)` for all `i < r`. -/
def labelCompat (f L₁ L₂ : PTm 2) (r z_f z₁ z₂ : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    inst2 L₁ (var 0) (Syn.shift z₁) ≐
      inst2 L₂ (inst2 f (var 0) (Syn.shift z_f)) (Syn.shift z₂))

ipra_subst labelCompat [subst_inst2, Syn.subst_shift, Syn.shift_subst]

theorem labelCompat_at (f L₁ L₂ : PTm 2) {r z_f z₁ z₂ i : PTm n}
    (h : Γ ⊢[PRAAx] labelCompat f L₁ L₂ r z_f z₁ z₂) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] inst2 L₁ i z₁ ≐ inst2 L₂ (inst2 f i z_f) z₂ := by
  have h0 : Γ ⊢[PRAAx] lt i r ⟶ inst2 L₁ i z₁ ≐ inst2 L₂ (inst2 f i z_f) z₂ := by
    simpa only [labelCompat, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact h0.impE hi

/-- **Squarefree Matching Uniqueness (`single_place_packets.md`, line 187)**:
If `L₂(·, z₂)` is injective on `[0, c)` (distinct irreducible factors), any two bounded maps
`f, g : [0, r) → [0, c)` compatible with `L₁(·, z₁)` and `L₂(·, z₂)` agree on `[0, r)`. -/
theorem squarefree_matching_unique (f g L₁ L₂ : PTm 2) (r c z_f z_g z₁ z₂ : PTm n)
    (hf : Γ ⊢[PRAAx] boundedInto f r c z_f)
    (hg : Γ ⊢[PRAAx] boundedInto g r c z_g)
    (hcf : Γ ⊢[PRAAx] labelCompat f L₁ L₂ r z_f z₁ z₂)
    (hcg : Γ ⊢[PRAAx] labelCompat g L₁ L₂ r z_g z₁ z₂)
    (hsqf : Γ ⊢[PRAAx] boundedInjective L₂ c z₂) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 f (var 0) (Syn.shift z_f) ≐ inst2 g (var 0) (Syn.shift z_g)) := by
  ipra_enter [hi] with [hf, hg, hcf, hcg, hsqf] using
    [subst_inst2, subst_boundedInto, subst_labelCompat, subst_boundedInjective]
  ipra_scope i sh Δ shifting [r, c, z_f, z_g, z₁, z₂]
  have hfi_lt := bounded_into_at f r' c' z_f' i hf hi
  have hgi_lt := bounded_into_at g r' c' z_g' i hg hi
  have hL_eq : Δ ⊢[PRAAx] inst2 L₂ (inst2 f i z_f') z₂' ≐ inst2 L₂ (inst2 g i z_g') z₂' :=
    (labelCompat_at f L₁ L₂ hcf hi).eqSymm.eqTrans (labelCompat_at g L₁ L₂ hcg hi)
  exact bounded_injective_at L₂ c' z₂' (inst2 f i z_f') (inst2 g i z_g') hsqf hfi_lt hgi_lt hL_eq

/-- **Diagonal Self-Pairing Collapse for a Squarefree Flag**:
When pairing a squarefree flag `(L, z)` against itself (`boundedInjective L r z`), every
label-compatible unsplit `r × r` contingency array `A` is the diagonal identity matching:
for every `i < r`, `rowMatch A r i x ≐ i`, `colMatch A r i x ≐ i`,
`cellVal A i i x ≐ rowSum A r i x`, `rowSum A r i x ≐ colSum A r i x`, and off-diagonal cells
`j < r` (`j ≠ i`) vanish (`cellVal A i j x ≐ zero`). -/
theorem squarefree_self_matching_id (A L : PTm 2) {r x z i : PTm n}
    (hrows : Γ ⊢[PRAAx] unsplitRows A r r x)
    (hcols : Γ ⊢[PRAAx] unsplitCols A r r x)
    (hcompat : Γ ⊢[PRAAx] labelCompat (rowMatchBody A) L L r (pairT r x) z z)
    (hsqf : Γ ⊢[PRAAx] boundedInjective L r z)
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx]
      (rowMatch A r i x ≐ i) ⋏
      (colMatch A r i x ≐ i) ⋏
      (cellVal A i i x ≐ rowSum A r i x) ⋏
      (rowSum A r i x ≐ colSum A r i x) ⋏
      Fm.all (lt (var 0) (Syn.shift r) ⟶
        neg (var 0 ≐ Syn.shift i) ⟶
        cellVal A (Syn.shift i) (var 0) (Syn.shift x) ≐ zero) := by
  have hrt := unsplit_row_col_roundtrip A hrows hcols hi
  let j₀ := rowMatch A r i x
  have hL_match : Γ ⊢[PRAAx] inst2 L j₀ z ≐ inst2 L i z :=
    (congrInst2 L (inst2_rowMatchBody A i r x).eqSymm (.eqRefl z)).eqTrans
      (labelCompat_at (rowMatchBody A) L L hcompat hi).eqSymm
  have hj₀_eq_i : Γ ⊢[PRAAx] j₀ ≐ i :=
    bounded_injective_at L r z j₀ i hsqf hrt.andE₁ hi hL_match
  have hcol_i : Γ ⊢[PRAAx] colMatch A r i x ≐ i :=
    (colMatch_congr A (.eqRefl r) hj₀_eq_i.eqSymm (.eqRefl x)).eqTrans hrt.andE₂.andE₁
  have hdiag : Γ ⊢[PRAAx] cellVal A i i x ≐ rowSum A r i x :=
    (cellVal_congr A (.eqRefl i) hj₀_eq_i.eqSymm (.eqRefl x)).eqTrans hrt.andE₂.andE₂.andE₁
  have hsum_eq : Γ ⊢[PRAAx] rowSum A r i x ≐ colSum A r i x :=
    hrt.andE₂.andE₂.andE₂.andE₁.eqTrans (colSum_congr A (.eqRefl r) hj₀_eq_i (.eqRefl x))
  have hoff : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      neg (var 0 ≐ Syn.shift i) ⟶
      cellVal A (Syn.shift i) (var 0) (Syn.shift x) ≐ zero) := by
    have hother := hrt.andE₂.andE₂.andE₂.andE₂
    ipra_enter [hj, hne] with [hj₀_eq_i] using [subst_cellVal]
    ipra_scope j sh Δ shifting [r, x, i, j₀]
    have h0 : Δ ⊢[PRAAx] lt j r' ⟶ neg (j ≐ j₀') ⟶ cellVal A i' j x' ≐ zero := by
      simpa only [j, r', x', i', j₀', Syn.shift, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_neg,
        subst_cellVal, PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using
        hother.allOpen.wk.wk
    have hne_j₀ : Δ ⊢[PRAAx] neg (j ≐ j₀') :=
      .impI (hne.wk.impE (Prf.hyp0.eqTrans hj₀_eq_i.wk))
    exact (h0.impE hj).impE hne_j₀
  exact .andI hj₀_eq_i (.andI hcol_i (.andI hdiag (.andI hsum_eq hoff)))

/-- **Uniqueness of Contributing Contingency Arrays Across Arbitrary Orders**:
For any two unsplit `r × c` contingency arrays `(A₁, x₁)` and `(A₂, x₂)` with the same row
marginals `rowSum A₁ c i x₁ ≐ rowSum A₂ c i x₂` that both match `(L₁, z₁)` to a squarefree
factor list `(L₂, z₂)` (`boundedInjective L₂ c z₂`), the two arrays induce identical row
matchings and identical cell dimensions at every `(i, j) ∈ [0, r) × [0, c)`. -/
theorem unsplit_contingency_unique_of_squarefree (A₁ A₂ L₁ L₂ : PTm 2)
    {r c x₁ x₂ z₁ z₂ i j : PTm n}
    (hr₁ : Γ ⊢[PRAAx] unsplitRows A₁ r c x₁)
    (hc₁ : Γ ⊢[PRAAx] unsplitCols A₁ r c x₁)
    (hr₂ : Γ ⊢[PRAAx] unsplitRows A₂ r c x₂)
    (hc₂ : Γ ⊢[PRAAx] unsplitCols A₂ r c x₂)
    (hL₁ : Γ ⊢[PRAAx] labelCompat (rowMatchBody A₁) L₁ L₂ r (pairT c x₁) z₁ z₂)
    (hL₂ : Γ ⊢[PRAAx] labelCompat (rowMatchBody A₂) L₁ L₂ r (pairT c x₂) z₁ z₂)
    (hsqf : Γ ⊢[PRAAx] boundedInjective L₂ c z₂)
    (hrow_eq : Γ ⊢[PRAAx] rowSum A₁ c i x₁ ≐ rowSum A₂ c i x₂)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx]
      (rowMatch A₁ c i x₁ ≐ rowMatch A₂ c i x₂) ⋏
      (cellVal A₁ i j x₁ ≐ cellVal A₂ i j x₂) := by
  have hbij₁ := unsplit_two_flag_bijection A₁ r c x₁ hr₁ hc₁
  have hbij₂ := unsplit_two_flag_bijection A₂ r c x₂ hr₂ hc₂
  have hmatch_all := squarefree_matching_unique (rowMatchBody A₁) (rowMatchBody A₂) L₁ L₂
    r c (pairT c x₁) (pairT c x₂) z₁ z₂
    hbij₁.andE₂.andE₁ hbij₂.andE₂.andE₁ hL₁ hL₂ hsqf
  have hmi_body : Γ ⊢[PRAAx] lt i r ⟶
      inst2 (rowMatchBody A₁) i (pairT c x₁) ≐ inst2 (rowMatchBody A₂) i (pairT c x₂) := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_pairT,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hmatch_all.allE i
  have hmi : Γ ⊢[PRAAx] rowMatch A₁ c i x₁ ≐ rowMatch A₂ c i x₂ :=
    (inst2_rowMatchBody A₁ i c x₁).eqSymm.eqTrans
      ((hmi_body.impE hi).eqTrans (inst2_rowMatchBody A₂ i c x₂))
  have hrt₁ := unsplit_row_col_roundtrip A₁ hr₁ hc₁ hi
  have hrt₂ := unsplit_row_col_roundtrip A₂ hr₂ hc₂ hi
  let j₁ := rowMatch A₁ c i x₁
  let j₂ := rowMatch A₂ c i x₂
  have hother₁ : Γ ⊢[PRAAx] lt j c ⟶ neg (j ≐ j₁) ⟶ cellVal A₁ i j x₁ ≐ zero := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_neg, subst_cellVal,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      hrt₁.andE₂.andE₂.andE₂.andE₂.allE j
  have hother₂ : Γ ⊢[PRAAx] lt j c ⟶ neg (j ≐ j₂) ⟶ cellVal A₂ i j x₂ ≐ zero := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_neg, subst_cellVal,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      hrt₂.andE₂.andE₂.andE₂.andE₂.allE j
  have hcell : Γ ⊢[PRAAx] cellVal A₁ i j x₁ ≐ cellVal A₂ i j x₂ := by
    ipra_cases (eq_or_ne j j₁) as [heq, hne]
      with [hj, hmi, hrow_eq, hrt₁, hrt₂, hother₁, hother₂]
    · have heq₂ : _ ⊢[PRAAx] j ≐ j₂ := heq.eqTrans hmi
      have hc1 : _ ⊢[PRAAx] cellVal A₁ i j x₁ ≐ rowSum A₁ c i x₁ :=
        (cellVal_congr A₁ (.eqRefl i) heq (.eqRefl x₁)).eqTrans hrt₁.andE₂.andE₂.andE₁
      have hc2 : _ ⊢[PRAAx] cellVal A₂ i j x₂ ≐ rowSum A₂ c i x₂ :=
        (cellVal_congr A₂ (.eqRefl i) heq₂ (.eqRefl x₂)).eqTrans hrt₂.andE₂.andE₂.andE₁
      exact hc1.eqTrans (hrow_eq.eqTrans hc2.eqSymm)
    · have hne₂ : _ ⊢[PRAAx] neg (j ≐ j₂) :=
        .impI (hne.wk.impE (Prf.hyp0.eqTrans hmi.wk.eqSymm))
      exact ((hother₁.impE hj).impE hne).eqTrans ((hother₂.impE hj).impE hne₂).eqSymm
  exact .andI hmi hcell

end LeanProofs.IPRA.Combinatorics.TwoFlagMatching
