import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResolvedEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedComposedChoice

/-! # A scalar test on the original local matrix

Supply a polynomial reading of the cleared block action. After
composition with the stable projector polynomial the test acts on
the original local matrix. Both its degree and its coefficient
data are independent of that individual matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalCyclicAction (sameTraces)
open RationalDetectingBlock (splitCost)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (scalarHorner stableArgs stableDepth companionCoefficients
  coefficientsIntegral nestingBound compositionData stable_coefficients)
open RationalMatrixValuation (modAt)
open RationalPrimeSplitting (resolved summand)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)
open RationalSumLinearity (scaledBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G : PTm 2} {p a s E u h L m K t U b e z V D : PTm n}

def localSplitArgs (G : PTm 2) (p a r U D e z : PTm n) :=
  compositionData (scaledBody companionCoefficients) G D (pred r) (stableArgs p a r U) e z

ipra_subst localSplitArgs [RationalMatrixHorner.subst_compositionData,PTm.subst_pred,
  RationalMatrixHorner.subst_stableArgs]

theorem resolved_local_test (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (hm : Γ ⊢[PRAAx] le one (m*h)) (hb : Γ ⊢[PRAAx] le one b)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (cost : Γ ⊢[PRAAx] le (splitCost p (summand K m h t) m h) a)
    (ia : Γ ⊢[PRAAx] integralRect p (clearedMonic b K m h t) (m*h) (m*h))
    (tr : Γ ⊢[PRAAx] sameTraces U (clearedMonic b K m h t) (m*h))
    (high : Γ ⊢[PRAAx] le (stableDepth p (m*h) U) a)
    (dim : Γ ⊢[PRAAx] le m (succ D))
    (large : Γ ⊢[PRAAx] le (nestingBound (pred (m*h)) e) D)
    (iv : Γ ⊢[PRAAx] integralRect p V m m)
    (hg : Γ ⊢[PRAAx] coefficientsIntegral G p e z)
    (link : Γ ⊢[PRAAx] modAt p (pieceDepth a) (scalarHorner G V m e z (succ e))
      (rationalEvaluation m h u L (clearedMonic b K m h t)) m m) :
    let x := localSplitArgs G p a (m*h) U D e z
    Γ ⊢[PRAAx] coefficientsIntegral companionCoefficients p D x ⋏
      lt (polynomialChoice companionCoefficients p a m D x V) (shearCandidateSize p a (a+one) m) := by
  have ok := resolved_polynomialChoice hp field prec row hm hb mem out cost ia tr high
  have ib := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ia
  exact polynomialChoice_compose hp dim large iv ib (stable_coefficients hp high) hg link ok

#print axioms resolved_local_test

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
