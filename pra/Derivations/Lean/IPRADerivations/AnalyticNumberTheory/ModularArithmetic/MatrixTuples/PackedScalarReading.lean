import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarTransfer
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSharedReading

/-! # Reading a local scalar relation with a shared representative

The test polynomial belongs to A, the representative for a signature.
The characteristic relation is certified using B, the prototype
matched by the local input Y. Both use the same block polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1510000
set_option maxRecDepth 29500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockKrylov (scaled_monic_integral)
open RationalCharacteristicVariation (coefficients_of_traces scalarHorner_of_traces)
open RationalCyclicAction (sameTraces)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (scalarHorner subst_scalarHorner stableDepth companionCoefficients
  coefficientsIntegral nestingBound monicAnnihilatorAt subst_monicAnnihilatorAt)
open RationalMatrixValuation (traceSignature modAt subst_modAt lowerAt)
open RationalPrimeSplitting (resolved coef deg subst_coef subst_deg resolved_of_sameTraces)
open RationalSignedInteger (natCode subst_natCode)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation blockReading blockReading_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a s E u h L m A B t Y : PTm n}

def scalarImage (p m h u L t Y : PTm n) :=
  let z := scaledReading (natCode (relationScale p h t)) (coef t) (deg t) h u L
  scalarHorner blockReading Y m (deg t) z (succ (deg t))

ipra_subst scalarImage [subst_scalarHorner,subst_deg,subst_scaledReading,subst_natCode,
  subst_relationScale,subst_coef]

def relationAt (p a m h u L t B Y : PTm n) :=
  let T := clearedMonic (relationScale p h t) B m h t
  monicAnnihilatorAt RationalCharacteristicVariation.coefficients p (pieceDepth a + pieceDepth a)
    (scalarImage p m h u L t Y) m (m*h) (pairT T (m*h))

ipra_subst relationAt [subst_monicAnnihilatorAt,subst_pieceDepth,subst_scalarImage,
  subst_pairT,subst_clearedMonic,subst_relationScale]

theorem relationAt.transfer
    (tr : Γ ⊢[PRAAx] sameTraces (clearedMonic (relationScale p h t) A m h t)
      (clearedMonic (relationScale p h t) B m h t) (m*h))
    (kill : Γ ⊢[PRAAx] relationAt p a m h u L t B Y) :
    Γ ⊢[PRAAx] relationAt p a m h u L t A Y := by
  refine .andI ((coefficients_of_traces tr (zero_le _)).eqTrans kill.andE₁) ?_
  ipra_rw [scalarHorner_of_traces (scalarImage p m h u L t Y) m tr (le_refl _)] using [subst_modAt]
  exact kill.andE₂

theorem resolved_scalar_reading (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (mb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (out : Γ ⊢[PRAAx] resolved E u A m h t)
    (width : Γ ⊢[PRAAx] le m a)
    (high : Γ ⊢[PRAAx] le (stableDepth p (m*h) (clearedMonic (relationScale p h t) A m h t)) a)
    (deep : Γ ⊢[PRAAx] le (relationDepth p m h t A B) (pieceDepth a))
    (long : Γ ⊢[PRAAx] le (nestingBound (m*h) (deg t)) (m+a))
    (eq : Γ ⊢[PRAAx] traceSignature p (pieceDepth a) m (m+a) (rationalEvaluation m h u L A) ≐
      traceSignature p (pieceDepth a) m (m+a) (rationalEvaluation m h u L B))
    (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (digits : Γ ⊢[PRAAx] traceSignature p (pieceDepth a) m (m+a) Y ≐
      traceSignature p (pieceDepth a) m (m+a) (rationalEvaluation m h u L B))
    (kill : Γ ⊢[PRAAx] relationAt p a m h u L t B Y) :
    let y := representativeArgs p a m h u L t A
    Γ ⊢[PRAAx] coefficientsIntegral companionCoefficients p (m+a) y ⋏
      lt (polynomialChoice companionCoefficients p a m (m+a) y Y) (shearCandidateSize p a (a+one) m) := by
  have hs := le_trans (pieceDepth_pos a) prec
  have dim : Γ ⊢[PRAAx] le m (succ (m+a)) := le_trans (le_add_right m a) (le_succ_self _)
  have tr := sameTraces_of_relation hp hs prec field row ia ib ma mb out.andE₁ deep dim long eq
  have ok := resolved_of_sameTraces field hm (relationScale_pos h t hp) out mb tr
  have scale := RationalPrimeDivisibility.nat_integral p (relationScale p h t) hp
  have ic := relationScale_integral h t hp
  have iv := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ib
  have link := rationalEvaluation_monic hp hs field.andE₁ row ib mb ic scale
  exact resolved_scalar_test hp field prec row hm (relationScale_pos h t hp) mb ok width
    (scaled_monic_integral hp ib scale ic) (scaled_monic_integral hp ia scale ic) tr high dim
    (le_trans (mul_le_mul_right _ (Common.succ_pred_le _)) long) iv iy
    (blockReading_integral hp row scale ic) (lowerAt prec link) digits (relationAt.transfer tr kill)

#print axioms relationAt.transfer
#print axioms resolved_scalar_reading

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
