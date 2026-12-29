import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLocalTraceTest
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResolvedTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedTraceAgreement

/-! # A scalar test with no lift to the number field

Use V for the local evaluation of a listed matrix. A fresh local
matrix Y only needs to agree on the power signature, and its
polynomial image must satisfy the same characteristic relation
through twice the piece precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1630000
set_option maxRecDepth 30700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalCyclicAction (sameTraces)
open RationalMatrixAlgebra (integralRect matEq_refl)
open RationalMatrixHorner (scalarHorner stableDepth companionCoefficients coefficientsIntegral
  stable_coefficients nestingBound scalarHorner_integral nestedHorner_traceAt
  scalarHorner_modAt monicAnnihilatorAt)
open RationalMatrixValuation (modAt eqAt traceSignature trace_modAt)
open RationalPrimeDivisibility (subtract_trans_at)
open RationalPrimeSplitting (resolved)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)
open RationalSumLinearity (scaledBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G : PTm 2}
  {p a s E u h L m K t U b e z V Y D : PTm n}

theorem resolved_scalar_test (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (hm : Γ ⊢[PRAAx] le one (m*h)) (hb : Γ ⊢[PRAAx] le one b)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (width : Γ ⊢[PRAAx] le m a)
    (ia : Γ ⊢[PRAAx] integralRect p (clearedMonic b K m h t) (m*h) (m*h))
    (iu : Γ ⊢[PRAAx] integralRect p U (m*h) (m*h))
    (tr : Γ ⊢[PRAAx] sameTraces U (clearedMonic b K m h t) (m*h))
    (high : Γ ⊢[PRAAx] le (stableDepth p (m*h) U) a)
    (dim : Γ ⊢[PRAAx] le m (succ D))
    (large : Γ ⊢[PRAAx] le (nestingBound (pred (m*h)) e) D)
    (iv : Γ ⊢[PRAAx] integralRect p V m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (hg : Γ ⊢[PRAAx] coefficientsIntegral G p e z)
    (link : Γ ⊢[PRAAx] modAt p (pieceDepth a) (scalarHorner G V m e z (succ e))
      (rationalEvaluation m h u L (clearedMonic b K m h t)) m m)
    (digits : Γ ⊢[PRAAx] traceSignature p (pieceDepth a) m D Y ≐ traceSignature p (pieceDepth a) m D V)
    (kill : Γ ⊢[PRAAx] monicAnnihilatorAt RationalCharacteristicVariation.coefficients p (pieceDepth a + pieceDepth a)
      (scalarHorner G Y m e z (succ e)) m (m*h) (pairT U (m*h))) :
    let x := localSplitArgs G p a (m*h) U D e z
    Γ ⊢[PRAAx] coefficientsIntegral companionCoefficients p D x ⋏
      lt (polynomialChoice companionCoefficients p a m D x Y) (shearCandidateSize p a (a+one) m) := by
  have hf := stable_coefficients hp high
  have iz := scalarHorner_integral G (succ e) hp iy hg
  have ivg := scalarHorner_integral G (succ e) hp iv hg
  have ib := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ia
  have eq := scalarHorner_modAt _ hp ivg ib hf (le_refl _) link
  have close := subtract_trans_at hp (nestedHorner_traceAt hp dim large iy iv hf hg digits)
    (trace_modAt hp eq)
  have cut := traceSplit_of_annihilator hp field prec row hm hb mem out width ia iu tr high iz kill close
  exact polynomialChoice_compose hp dim large iy iz hf hg (eqAt hp (matEq_refl _ _ _))
    (traceSplit.polynomial hp iz hf cut)

#print axioms resolved_scalar_test

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
