import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLeadingPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairedBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction

/-! # Nonvanishing of products in the two orders of a weighted pairing -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (matNeg matNeg_congr_matEq determinant_transpose matAdd_neg_cancel)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matNeg)
open RationalPairedBlocks (pairing_swap)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J X Y A B W d j : PTm n}

theorem swap_transpose
    (sj : Γ ⊢[PRAAx] symmetric J d)
    (first : Γ ⊢[PRAAx] matEq (pairing J X Y d j) (matNeg A j j) j j)
    (second : Γ ⊢[PRAAx] matEq (pairing J Y X d j) (matNeg B j j) j j) :
    Γ ⊢[PRAAx] matEq B (transpose A j j) j j := by
  have flip := matEq_trans (matEq_symm second) (matEq_trans (pairing_swap J X Y d j sj)
    (matEq_trans (transpose_congr_matEq first) (transpose_matNeg A j j)))
  have neg (M : PTm n) := matEq_eq_matNeg_of_matAdd_zero (matAdd_neg_cancel (Γ := Γ) M j j)
  exact matEq_trans (neg B)
    (matEq_trans (matNeg_congr_matEq flip) (matEq_symm (neg (transpose A j j))))

theorem swap_determinant
    (sj : Γ ⊢[PRAAx] symmetric J d)
    (first : Γ ⊢[PRAAx] matEq (pairing J X Y d j) (matNeg A j j) j j)
    (second : Γ ⊢[PRAAx] matEq (pairing J Y X d j) (matNeg B j j) j j) :
    Γ ⊢[PRAAx] rationalEq (determinant B j) (determinant A j) := by
  have eq := swap_transpose sj first second
  exact rationalEq_trans (determinant_congr_matEq _ _ j eq) (determinant_transpose A j)

theorem weighted_swap
    (sj : Γ ⊢[PRAAx] symmetric J d)
    (first : Γ ⊢[PRAAx] matEq (pairing J X Y d j) (matNeg (matMul W A j j j) j j) j j)
    (second : Γ ⊢[PRAAx] matEq (pairing J Y X d j) (matNeg (matMul W B j j j) j j) j j)
    (weight : Γ ⊢[PRAAx] nonzero (determinant W j))
    (nz : Γ ⊢[PRAAx] nonzero (determinant A j)) :
    Γ ⊢[PRAAx] nonzero (determinant B j) := by
  have eq := rationalEq_trans (rationalEq_symm (determinant_matMul (Γ := Γ) W B j))
    (rationalEq_trans (swap_determinant sj first second) (determinant_matMul W A j))
  have prod := nonzero_of_rationalEq ((nonzero_multiply_iff _ _).iffMpr (.andI weight nz)) eq
  exact ((nonzero_multiply_iff _ _).iffMp prod).andE₂

#print axioms swap_transpose
#print axioms swap_determinant
#print axioms weighted_swap

end LeanProofs.IPRA.Analysis.RationalMetricPairing
