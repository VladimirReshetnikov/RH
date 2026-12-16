import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTests

/-! # Dual coordinates for trace tests

Changing the test columns by the transposed inverse trace metric
recovers the block rows. Multiplying their Gram matrix on the right
by the transposed trace metric then restores the original columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (transpose_identityMat)
open RationalKroneckerProduct (matKron_id matMul_matKron matKron_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram traceForm blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h G H Y v w : PTm n}

def dualTests (Y T v w h : PTm n) :=
  matMul Y (transpose (blockMetric (ratInv T h) w h) (w*h) (w*h)) (v*h) (w*h) (w*h)

ipra_subst dualTests [subst_matMul,subst_transpose,subst_blockMetric,subst_ratInv]

theorem restore (Y T v w h : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] matEq (matMul (dualTests Y T v w h) (transpose (blockMetric T w h) (w*h) (w*h))
      (v*h) (w*h) (w*h)) Y (v*h) (w*h) := by
  let m := w*h
  let D := blockMetric (ratInv T h) w h
  let L := blockMetric T w h
  have unit := matEq_trans (matMul_matKron (Γ := Γ) (identityMat w) T (identityMat w) (ratInv T h)
      w w w h h h)
    (matEq_trans (matKron_congr_matEq (matMul_id_left (identityMat w) w w) (ratInv_mul_right T h nz))
      (matKron_id w h))
  have inv := matEq_trans (matEq_symm (transpose_matMul L D m m m))
    (matEq_trans (transpose_congr_matEq unit) (transpose_identityMat m))
  exact matEq_trans (matMul_assoc Y _ _ (v*h) m m m)
    (matEq_trans (matMul_congr_right Y (v*h) m m inv) (matMul_id_right Y (v*h) m))

theorem dual_forms (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a v w h Y)
    (metric : Γ ⊢[PRAAx] matEq H (traceForm (basisTraceGram E C h) G v h) (v*h) (v*h)) :
    let T := basisTraceGram E C h
    let Z := dualTests Y T v w h
    let B := dualRows T G Y v w h
    let J := matMul B Y (w*h) (v*h) (w*h)
    Γ ⊢[PRAAx] isBlockAlgMat E a w v h B ⋏ matEq (forms H Z (v*h) (w*h)) B (w*h) (v*h) ⋏
      matEq (matMul (metricGram H Z (v*h) (w*h)) (transpose (blockMetric T w h) (w*h) (w*h))
        (w*h) (w*h) (w*h)) J (w*h) (w*h) := by
  intro T Z B J
  let m := w*h
  let b := v*h
  let D := blockMetric (ratInv T h) w h
  have tr := trace_tests star nz hg hy metric
  have rows := matEq_trans (selected_rows H Y (transpose D m m) b m m)
    (matEq_trans (matMul_congr_left (forms H Y b m) m m b (transpose_transpose D m m))
      (matEq_symm tr.andE₂.andE₂))
  refine .andI tr.andE₁ (.andI rows ?_)
  exact matEq_trans (matMul_assoc (forms H Z b m) Z _ m b m m)
    (matEq_trans (matMul_congr_right _ m b m (restore Y T v w h nz)) (matMul_congr_left Y m b m rows))

#print axioms dual_forms

end LeanProofs.IPRA.Analysis.RationalSelectedTests
