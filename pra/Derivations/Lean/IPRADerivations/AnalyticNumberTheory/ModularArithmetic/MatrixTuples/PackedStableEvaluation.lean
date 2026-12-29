import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHornerEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationScale
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedArrowEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralFitting

/-! # Reading the stable projector on a single split factor

Clear the action by a positive integer b. The polynomial obtained
from a representative with the same power traces reads the stable
projector of the original action, scaled by the common prime power.
The exponent for clearing its coefficients is independent of the
precision of the local reading. -/

set_option autoImplicit false
set_option maxHeartbeats 1140000
set_option maxRecDepth 22300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_scale)
open RationalCyclicAction (sameTraces)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (scalarHorner stableArgs stableDepth companionCoefficients
  stable_coefficients scaled_stable_polynomial)
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation (modAt eqAt transAt)
open RationalSignedInteger (natCode)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)
open RationalStableProjector (fitting)
open RationalStarAlgebraTraceForm (isCommRatAlg)
open RationalSumLinearity (scaledBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k E u h L m A U b : PTm n}

theorem rationalEvaluation_stable (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (hm : Γ ⊢[PRAAx] le one (m*h)) (hb : Γ ⊢[PRAAx] le one b)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (ia : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode b) A (m*h) (m*h)) (m*h) (m*h))
    (tr : Γ ⊢[PRAAx] sameTraces U (scaleMat (natCode b) A (m*h) (m*h)) (m*h))
    (high : Γ ⊢[PRAAx] le (stableDepth p (m*h) U) a) :
    let r := m*h
    let V := rationalEvaluation m h u L (scaleMat (natCode b) A r r)
    Γ ⊢[PRAAx] modAt p k (scalarHorner (scaledBody companionCoefficients) V m
      (pred r) (stableArgs p a r U) (succ (pred r)))
      (scaledEvaluation p a m h u L (fitting A r)) m m := by
  have e := scaled_stable_polynomial p a hm hb tr
  exact transAt hp (rationalEvaluation_horner hp hk alg row ia (isBlockAlgMat_scale _ mem)
    (stable_coefficients hp high)) (eqAt hp (rationalEvaluation_congr m h u L e))

#print axioms rationalEvaluation_stable

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
