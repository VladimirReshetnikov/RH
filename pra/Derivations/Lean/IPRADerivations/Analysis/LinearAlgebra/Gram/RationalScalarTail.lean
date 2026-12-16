import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTailSpan
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDifferenceRight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuotientRight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockImageVolume


/-! # Volume of the divided difference on the complementary columns

Restrict the field scalar to the image of U − V. The last columns
of the cut give a rational basis there, even if their lifts are
not field-linear. Division by the level commutes with this action. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_sub)
open RationalBlockRank (image_volume)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLocalQuotient (quotient)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric inRegAlg)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a P P' H U V G e m τ M f k h i W Δ : PTm n}

theorem tail_power (x : Cut n) (X : PTm n)
    (field : Γ ⊢[PRAAx] isRatField E a h) (hh : Γ ⊢[PRAAx] le one h)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k h V)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W)
    (size : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant W h)) (natCode Δ))
    (dim : Γ ⊢[PRAAx] m ≐ h*i) :
    let b := k*h
    let A := pairingDifference P H U V X x.last b m
    let B := pairingDifference P' (metricGram P' U b b) U V X x.last b m
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] matEq P (matMul P' (blockMetric W k h) b b b) b b) →
    (Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f) →
    (Γ ⊢[PRAAx] integerMatrix (quotient M A m) m) →
    (Γ ⊢[PRAAx] integerMatrix (quotient M B m) m) →
    (Γ ⊢[PRAAx] magnitude (determinant (quotient M A m) m) ≐
      magnitude (determinant (quotient M B m) m)*pw Δ i) := by
  intro b A B sp pp iso twist data ia ib
  have span := x.tail_image sp pp data
  have vol := image_volume field (isBlockAlgMat_sub hu hv) hw
    (matEq_refl (matMul (RationalMatrixTraceAndProjectors.matSub U V b b) x.last b b m) b m)
    span.andE₁ span.andE₂
  have eq := difference_right X iso twist vol.andE₂.andE₁
  have deg := Common.mul_cancel_eq (Common.pos_of_one_le hh) (vol.andE₁.eqSymm.eqTrans dim)
  have res := quotient_power eq vol.andE₂.andE₂ size ia ib
  exact res.eqTrans (congrMul (.eqRefl _) (by ipra_rw [deg]))

#print axioms tail_power

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
