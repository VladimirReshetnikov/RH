import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricPairing

/-! # Computing the transported columns of a square isometry

Two isometries have a common source form. Pull the second image
through the inverse of the first map to get the columns used by
the difference estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H U V b : PTm n}

def transport (U V Y b m : PTm n) := matMul (ratInv U b) (matMul V Y b b m) b b m

ipra_subst transport [subst_ratInv,subst_matMul]

theorem isometry_nonzero (nz : Γ ⊢[PRAAx] nonzero (determinant H b))
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U b b) H b b) :
    Γ ⊢[PRAAx] nonzero (determinant U b) := by
  have det := determinant_congr_matEq _ _ _ hu
  have nz := nonzero_of_rationalEq nz det
  have prod := determinant_matMul (Γ := Γ) (matMul (transpose U b b) G b b b) U b
  have h := nonzero_of_rationalEq nz (RationalDivision.rationalEq_symm prod)
  exact ((nonzero_multiply_iff _ _).iffMp h).andE₂

theorem transport_image (V Y m : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U b b) H b b) :
    Γ ⊢[PRAAx] matEq (matMul U (transport U V Y b m) b b m) (matMul V Y b b m) b m := by
  have inv := ratInv_mul_right U b (isometry_nonzero (symmetric_positive_nonzero H b sh ph) hu)
  exact matEq_trans (matEq_symm (matMul_assoc U (ratInv U b) (matMul V Y b b m) b b b m))
    (matEq_trans (matMul_congr_left _ b b m inv) (matMul_id_left _ _ _))

theorem transport_pairing (X Y m : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U b b) H b b)
    (hv : Γ ⊢[PRAAx] matEq (metricGram G V b b) H b b) :
    let W := transport U V Y b m
    Γ ⊢[PRAAx] matEq (metricGram H Y b m) (metricGram H W b m) m m ⋏
      matEq (pairing H X (matSub Y W b m) b m)
        (matSub (pairing H X Y b m)
          (pairing G (matMul U X b b m) (matMul V Y b b m) b m) m m) m m := by
  have hw := transport_image V Y m sh ph hu
  exact .andI (transported_gram G H U V Y _ b b m hu hv hw)
    (transported_difference G H U V X Y _ b b m hu hw)

#print axioms isometry_nonzero
#print axioms transport_image
#print axioms transport_pairing

end LeanProofs.IPRA.Analysis.RationalMetricPairing
