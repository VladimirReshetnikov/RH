import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedArrowEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalArrowPair
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCommutingPlane

/-! # Evaluating intertwiners after clearing both denominators

The transition and the action can have different denominators.
For two actions with a common clearing exponent l, only l digits
are needed to pass from their scaled evaluations to the given
local representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_scale)
open RationalEntryExpansion (cleared)
open RationalMatrixAlgebra
open RationalDivision (rationalEq_refl)
open RationalMatrixScaling (scaleMat scalarMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixValuation
open RationalSignedInteger (natCode)
open RationalSlicedFrame (arrowPair cancel_intertwining clearPower clearPower_product)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e k s l E u h m L S T A P K J V W : PTm n}

theorem scaledEvaluation_intertwine (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (ia : Γ ⊢[PRAAx] cleared p e A (m*h) (m*h))
    (iS : Γ ⊢[PRAAx] cleared p a S (m*h) (m*h))
    (ip : Γ ⊢[PRAAx] cleared p e P (m*h) (m*h))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h S)
    (act : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul A S b b b) (matMul S P b b b) b b) :
    let X := scaledEvaluation p a m h u L S
    Γ ⊢[PRAAx] modAt p s (matMul (scaledEvaluation p e m h u L A) X m m m)
      (matMul X (scaledEvaluation p e m h u L P) m m m) m m := by
  refine rationalEvaluation_intertwine hp hs alg row ia iS ip (isBlockAlgMat_scale _ ha)
    (isBlockAlgMat_scale _ mem) ?_
  refine matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (matEq_trans
    (scaleMat_congr_matEq (rationalEq_refl _) ?_) (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)))
  exact matEq_trans (scaleMat_mul_right _ _ _ _ _ _) (matEq_trans
    (scaleMat_congr_matEq (rationalEq_refl _) act) (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)))

theorem evaluation_action_map (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (prec : Γ ⊢[PRAAx] le (l+k) s)
    (ik : Γ ⊢[PRAAx] cleared p l K (m*h) (m*h))
    (iS : Γ ⊢[PRAAx] cleared p a S (m*h) (m*h))
    (ij : Γ ⊢[PRAAx] cleared p l J (m*h) (m*h))
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h S)
    (act : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul K S b b b) (matMul S J b b b) b b)
    (left : Γ ⊢[PRAAx] modAt p s (scaledEvaluation p l m h u L K) (clearPower p l V m) m m)
    (right : Γ ⊢[PRAAx] modAt p s (scaledEvaluation p l m h u L J) (clearPower p l W m) m m) :
    let X := scaledEvaluation p a m h u L S
    Γ ⊢[PRAAx] modAt p k (matMul V X m m m) (matMul X W m m m) m m := by
  have h := scaledEvaluation_intertwine hp hs alg row ik iS ij hk mem act
  exact symmAt hp (cancel_intertwining hp (integral_scaledEvaluation hp row iS)
    (lowerAt prec right) (lowerAt prec left) (symmAt hp (lowerAt prec h)))

#print axioms scaledEvaluation_intertwine
#print axioms evaluation_action_map

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
