import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDeterminantOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Diagonal bounds from a common scalar block

Right multiplication by the repeated metric T turns each diagonal
block N I into N T. Only the diagonal entries of T need a bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply_monotone)
open RationalBlockSchur (blk blk_at blk_congr_matEq subst_blk)
open RationalBorderScale (border subst_border)
open RationalDeterminantOrder (diagLe diagLe_at subst_diagLe)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_refl)
open RationalKernelProduct (scalar_rows)
open RationalKroneckerProduct (kron_quo_lt)
open RationalLocalInversion (scaleMat_at)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric blk_mul_blockMetric_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B w h N A T x r : PTm n}

def blockDiagonal (B w h N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift w) ⟶ matEq (blk (Syn.shift B) (var 0) (var 0) (Syn.shift h))
    (border (Syn.shift N) (Syn.shift h)) (Syn.shift h) (Syn.shift h))

ipra_subst blockDiagonal [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_blk,subst_border]

theorem blockDiagonal_at (diag : Γ ⊢[PRAAx] blockDiagonal B w h N) (hr : Γ ⊢[PRAAx] lt r w) :
    Γ ⊢[PRAAx] matEq (blk B r r h) (border N h) h h := by
  ipra_elim diag at r with [hr] using [blockDiagonal,subst_matEq,subst_blk,subst_border]

theorem block_cap_at (hh : Γ ⊢[PRAAx] le one h)
    (diag : Γ ⊢[PRAAx] blockDiagonal B w h N)
    (cap : Γ ⊢[PRAAx] diagLe T (identityMat h) h)
    (eq : Γ ⊢[PRAAx] matEq A (matMul B (blockMetric T w h) (w*h) (w*h) (w*h)) (w*h) (w*h))
    (hx : Γ ⊢[PRAAx] lt x (w*h)) :
    Γ ⊢[PRAAx] rationalLE (cell A x x) (cell (border N (w*h)) x x) := by
  let r := quo x h
  let i := rem x h
  have div := div_mod_at (x := x) (Common.pos_of_one_le hh)
  have hr := kron_quo_lt hx
  have hi := div.andE₂
  have block := matEq_trans (blk_congr_matEq eq hr hr)
    (matEq_trans (blk_mul_blockMetric_right B T w w h r r hr hr)
      (matEq_trans (matMul_congr_left T h h h (blockDiagonal_at diag hr)) (scalar_rows N T h h)))
  have pos := div.andE₁.eqTrans (congrAdd (mul_comm h r) (.eqRefl i))
  have read := (cell_congr (.eqRefl A) pos pos).eqTrans (blk_at A r r h i i hi hi).eqSymm
  have left := rationalEq_trans (rationalEq_of_eq read)
    (rationalEq_trans (matEq_at block hi hi) (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ hi hi)))
  have unit := (identityMat_diag h i i hi hi (.eqRefl _)).eqTrans
    (identityMat_diag (w*h) x x hx hx (.eqRefl _)).eqSymm
  have bound := rationalLE_congr (.eqRefl _) unit (diagLe_at cap hi)
  exact rationalLE_of_rationalEq (rationalEq_symm left)
    (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ hx hx).eqSymm)
    (multiply_monotone _ _ _ (natCode_nonnegative N) bound)

theorem block_cap (hh : Γ ⊢[PRAAx] le one h)
    (diag : Γ ⊢[PRAAx] blockDiagonal B w h N)
    (cap : Γ ⊢[PRAAx] diagLe T (identityMat h) h)
    (eq : Γ ⊢[PRAAx] matEq A (matMul B (blockMetric T w h) (w*h) (w*h) (w*h)) (w*h) (w*h)) :
    Γ ⊢[PRAAx] diagLe A (border N (w*h)) (w*h) := by
  unfold diagLe
  ipra_enter [hx] with [hh,diag,cap,eq] using [subst_blockDiagonal,subst_diagLe,subst_identityMat,
    subst_matEq,subst_matMul,subst_blockMetric,subst_rationalLE,subst_cell,subst_border]
  exact block_cap_at hh diag cap eq hx

#print axioms block_cap

end LeanProofs.IPRA.Analysis.RationalSelectedTests
