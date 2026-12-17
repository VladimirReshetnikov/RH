import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSaturationPower
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionFactor

/-! # Trace discriminant contribution of a saturated frame section -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open PairedDiscriminants (magnitude)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_symm)
open RationalIntegralBlocks (integerRect integerBasis)
open RationalIntegralProjection (rank sectionOf)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C G A B R Y w u v h : PTm n}

theorem section_power (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] unitTop E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (ib : Γ ⊢[PRAAx] integerRect B (u*h) w) (iy : Γ ⊢[PRAAx] integerRect Y w (v*h))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (upper : Γ ⊢[PRAAx] le (rank B (u*h) w) (v*h))
    (cols : Γ ⊢[PRAAx] matEq A (matMul B Y (u*h) w (v*h)) (u*h) (v*h)) :
    let d := u*h
    let q := v*h
    let T := basisTraceGram E C h
    let H := traceForm T G u h
    (Γ ⊢[PRAAx] symmetric H d) →
    (Γ ⊢[PRAAx] matEq R (matMul (transpose (matMul B Y d w q) d q) H q d d) q d) →
    (Γ ⊢[PRAAx] nonzero (sectionDet R q d)) →
    (Γ ⊢[PRAAx] le (pw (magnitude (determinant T h)) v) (sectionPair R H B q d w)) := by
  intro d q T H sym rows nz
  have size := frame_rank rows nz upper
  have fac := RationalFrameIndex.factor ib iy size
  have split := pair_factor (sectionOf R q d) fac.andE₂ rows
  have prod := (nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq nz (rationalEq_symm split))
  have inv := nonzero_of_rationalEq prod.andE₁ (determinant_matMul _ _ q)
  exact saturation_power field star ic basis pow hh hg ig (integral_basis ib size).andE₁
    (integral_section nz) ha (matEq_trans cols fac.andE₂) inv sym prod.andE₂

#print axioms section_power

end LeanProofs.IPRA.Analysis.RationalMetricGraph
