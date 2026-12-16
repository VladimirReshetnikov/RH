import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingPivots
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairedBlocks

/-! # Positive Gram pivots for the first block of a nonsingular pairing -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (determinant_transpose)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPairedBlocks (pairing_swap)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H E X R b q : PTm n}

theorem minor_pivots (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (eq : Γ ⊢[PRAAx] matEq (pairing H E X b q) R q q)
    (nz : Γ ⊢[PRAAx] nonzero (determinant R q)) :
    Γ ⊢[PRAAx] positivePivots (metricGram H E b q) q :=
  pivots_of_invertible_product H (matMul (transpose X b q) H q b b) E b q (transpose R q q) sh ph
    (nonzero_of_rationalEq nz (determinant_transpose R q))
    (matEq_trans (pairing_swap H E X b q sh) (transpose_congr_matEq eq))

#print axioms minor_pivots

end LeanProofs.IPRA.Analysis.RationalMetricPairing
