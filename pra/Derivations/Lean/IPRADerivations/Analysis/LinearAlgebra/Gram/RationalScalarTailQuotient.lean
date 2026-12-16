import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarTail

import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTailQuotient

/-! # Integrality of the pairing after removing the trace scalar

Keep the original constraint kernels, integral lifts and level
congruence. Only the two metrics and the correction terms change. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIndependentColumns (selectedRank)
open RationalLocalQuotient (quotient)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a h k u v W Δ P P' H U V G G' A B R S L T r : PTm n}
variable {J O j t e τ σ M N f F F' Q m K : PTm n}

theorem scalar_quotient (x y : Side n) (w : Frame n)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W)
    (hΔ : Γ ⊢[PRAAx] le one Δ)
    (size : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant W h)) (natCode Δ))
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k h V)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a k u h B)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a u u h w.move)
    (hs : Γ ⊢[PRAAx] isBlockAlgMat E a v u h S)
    (hm : Γ ⊢[PRAAx] le one M) :
    let b := k*h
    let d := u*h
    let s := v*h
    let D := pairingDifference P' (metricGram P' U b b) U V x.cut.last y.cut.last b m
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] matEq P (matMul P' (blockMetric W k h) b b b) b b) →
    (Γ ⊢[PRAAx] matEq G (matMul G' (blockMetric W u h) d d d) d d) →
    (Γ ⊢[PRAAx] integerMatrix G' d) →
    (Γ ⊢[PRAAx] w.valid y x Q F' F j t d M τ) →
    (Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m) →
    (Γ ⊢[PRAAx] x.lifted P H U V J O b j t e τ T M N f R A r d) →
    (Γ ⊢[PRAAx] y.lifted P H U V J O b j t e σ T M N f S B s d) →
    (Γ ⊢[PRAAx] differenceIdentity P H U V A B G w.move R S L K d b r s) →
    (Γ ⊢[PRAAx] integerMatrix (quotient M D m) m) := by
  intro b d s D iso ps gs ig back rank left right link
  have eq := kernel_scalar field hw hΔ size hu hv hb hk hs iso ps gs link
  have l := x.tail_at_rank left rank
  have z := y.tail_at_rank right rank
  have c := w.congruence back
  exact kernel_quotient hm ig c.andE₁ c.andE₂ l.andE₁ l.andE₂.andE₁ l.andE₂.andE₂
    z.andE₁ z.andE₂.andE₁ z.andE₂.andE₂ eq

#print axioms scalar_quotient

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
