import IPRADerivations.Analysis.RationalArithmetic.Grids.RationalIntegerRounding
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedLength
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScaling

/-! # Rounding rational matrices on a common grid

The integer table records grid indices. After rescaling it by the grid
spacing, each entry differs from its input by at most one grid step. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegerRounding

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell subst_cell table subst_table)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalAlgebra (multiply_congr)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalDivision (subtract_congr)
open RationalEmbeddedLength (entries column)
open RationalGaussianEmbedding (subst_embed embed_congr)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (denominatorOf_congr)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at)
open RationalSignedInteger (natCode subst_natCode)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body : PTm 3 :=
  nearest (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1))

def matrix (c Z m k : PTm n) := table body m k (pairT c Z)

ipra_subst matrix [subst_table,subst_pairT]

theorem matrix_at (c Z m k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (matrix c Z m k) i j ≐ nearest c (cell Z i j) := by
  ipra_table hi hj [body,subst_nearest,subst_cell]

theorem integer_matrix (c Z m k : PTm n) :
    Γ ⊢[PRAAx] integerRect (matrix c Z m k) m k := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_matrix,subst_cell,subst_denominatorOf]
  exact (denominatorOf_congr (matrix_at _ _ _ _ _ _ hi hj)).eqTrans (integer _ _)

theorem matrix_error (Z m k : PTm n) {c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] entries (matSub Z (scaleMat (natCode c) (matrix c Z m k) m k) m k) m k c := by
  unfold entries column
  ipra_enter [hj,hi] with [hc] using [subst_matSub,subst_scaleMat,subst_matrix,subst_natCode,
    subst_cell,subst_embed,subst_bounded]
  ipra_scope [j,i] sh Δ shifting [Z,c]
  refine bound_congr (embed_congr (Prf.eqSymm ?_)) (.eqRefl _) (.eqRefl _) (error c' (cell Z' i j) hc)
  exact (matSub_at _ _ _ _ _ _ hi hj).eqTrans (subtract_congr (.eqRefl _)
    ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans
      (multiply_congr (.eqRefl _) (matrix_at _ _ _ _ _ _ hi hj))))

#print axioms matrix_at
#print axioms integer_matrix
#print axioms matrix_error

end LeanProofs.IPRA.Analysis.RationalIntegerRounding
