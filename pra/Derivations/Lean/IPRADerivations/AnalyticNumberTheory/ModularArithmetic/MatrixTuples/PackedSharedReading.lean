import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRelationTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalResolvedTransfer
import IPRADerivations.Core.PredecessorBounds

/-! # Sharing the same splitting test across a local signature

Fix a relation on a representative A. At a matching matrix B, use
exactly the coefficients computed from A and its relation. Both
the separation and projector costs are functions of the rational
data alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 27200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDetectingBlock (splitCost)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (stableDepth companionCoefficients coefficientsIntegral nestingBound)
open RationalMatrixValuation (traceSignature)
open RationalPrimeSplitting (resolved summand deg resolved_of_sameTraces)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a s E u h L m A B t : PTm n}

def representativeArgs (p a m h u L t A : PTm n) :=
  relationArgs p a m h u L t (clearedMonic (relationScale p h t) A m h t) (m+a)

ipra_subst representativeArgs [subst_relationArgs,subst_clearedMonic,subst_relationScale]

theorem resolved_reading_of_signature (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (mb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (out : Γ ⊢[PRAAx] resolved E u A m h t)
    (cost : Γ ⊢[PRAAx] le (splitCost p (summand B m h t) m h) a)
    (high : Γ ⊢[PRAAx] le (stableDepth p (m*h) (clearedMonic (relationScale p h t) A m h t)) a)
    (deep : Γ ⊢[PRAAx] le (relationDepth p m h t A B) (pieceDepth a))
    (long : Γ ⊢[PRAAx] le (nestingBound (m*h) (deg t)) (m+a))
    (eq : Γ ⊢[PRAAx] traceSignature p (pieceDepth a) m (m+a) (rationalEvaluation m h u L A) ≐
      traceSignature p (pieceDepth a) m (m+a) (rationalEvaluation m h u L B)) :
    let y := representativeArgs p a m h u L t A
    let V := rationalEvaluation m h u L B
    Γ ⊢[PRAAx] coefficientsIntegral companionCoefficients p (m+a) y ⋏
      lt (polynomialChoice companionCoefficients p a m (m+a) y V) (shearCandidateSize p a (a+one) m) := by
  have k := le_trans (le_add_right _ _) prec
  have hs := le_trans (pieceDepth_pos a) k
  have dim : Γ ⊢[PRAAx] le m (succ (m+a)) := le_trans (le_add_right m a) (le_succ_self _)
  have tr := sameTraces_of_relation hp hs k field row ia ib ma mb out.andE₁ deep dim long eq
  have ok := resolved_of_sameTraces field hm (relationScale_pos h t hp) out mb tr
  exact resolved_reading hp field prec row hm ib mb ok cost tr high dim
    (le_trans (mul_le_mul_right _ (Common.succ_pred_le _)) long)

#print axioms resolved_reading_of_signature

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
