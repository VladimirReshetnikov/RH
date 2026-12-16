import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # A metric left inverse for independent columns

The two multiplication orders give the identity on coordinates and the
metric projector on the ambient space. The projector factorization is
unconditional. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricGram_symmetric metricProjector)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def metricLeft (G V m r : PTm n) :=
  matMul (ratInv (metricGram G V m r) r) (matMul (transpose V m r) G r m m) r r m

ipra_subst metricLeft [subst_matMul, subst_ratInv, subst_metricGram, subst_transpose]

theorem metric_left (G V m r : PTm n) (sym : Γ ⊢[PRAAx] symmetric G m)
    (pos : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r) :
    Γ ⊢[PRAAx] matEq (matMul (metricLeft G V m r) V r m r) (identityMat r) r r :=
  matEq_trans (matMul_assoc _ _ V r r m r)
    (ratInv_mul_left _ r (symmetric_positive_nonzero _ r (metricGram_symmetric G V m r sym) pos))

theorem metric_right (G V m r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul V (metricLeft G V m r) m r m) (metricProjector G V m r) m m :=
  matEq_symm (matEq_trans (matMul_assoc _ (transpose V m r) G m r m m)
    (matMul_assoc V _ _ m r r m))

#print axioms metric_left
#print axioms metric_right

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
