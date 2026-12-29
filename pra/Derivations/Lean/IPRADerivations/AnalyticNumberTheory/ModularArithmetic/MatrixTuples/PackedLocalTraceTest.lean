import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResolvedEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalCharacteristic
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStableProjectorAt
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalResidueTriangle

/-! # Detecting a proper projector on a local matrix

The local argument Z need not come from an exact block matrix.
The characteristic polynomial of U is only required to vanish on
Z to twice the piece precision. A separate trace comparison with
the evaluated block matrix ensures the resulting split is proper. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 29300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockKrylov (monic_block)
open RationalCyclicAction (sameTraces)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (scalarHorner stableArgs stableDepth companionCoefficients
  monicAnnihilatorAt stable_projectorAt)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalMatrixValuation (modAt lowerAt trace_modAt)
open RationalPrimeDivisibility (subtract_trans_at)
open RationalPrimeSplitting (resolved)
open RationalPrimeSumFloor (atLeast)
open RationalQuotientRemoval (count_pos count_lt)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation trace_scaled_projector)
open RationalSumLinearity (scaledBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a s E u h L m K t U b Z : PTm n}

theorem traceSplit_of_annihilator (hp : Γ ⊢[PRAAx] prime p)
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
    (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (kill : Γ ⊢[PRAAx] monicAnnihilatorAt RationalCharacteristicVariation.coefficients p (pieceDepth a + pieceDepth a)
      Z m (m*h) (pairT U (m*h)))
    (close :
      let P := fun X => scalarHorner (scaledBody companionCoefficients) X m (pred (m*h))
        (stableArgs p a (m*h) U) (succ (pred (m*h)))
      let V := rationalEvaluation m h u L (clearedMonic b K m h t)
      Γ ⊢[PRAAx] atLeast p (ZT.ofNat (pieceDepth a))
        (RationalDivision.subtract (matTrace (P Z) m) (matTrace (P V) m))) :
    Γ ⊢[PRAAx] traceSplit p a m (scalarHorner (scaledBody companionCoefficients) Z m
      (pred (m*h)) (stableArgs p a (m*h) U) (succ (pred (m*h)))) := by
  have hs := le_trans (pieceDepth_pos a) prec
  have hh := OrderTactics.one_le_of_mul_right hm
  have f := monic_block field.andE₁ out.andE₁ mem
  have base := rationalEvaluation_stable hp hs field.andE₁ row hm hb f ia tr high
  ipra_obtain ⟨_,memP,sq,_,live,proper⟩ := out
  have exactTrace := trace_scaled_projector (pw p a) hp field memP sq (lowerAt prec row.andE₂.andE₂.andE₁)
  have transfer := subtract_trans_at hp (trace_modAt hp (lowerAt prec base)) exactTrace
  have small := lt_of_le_of_lt (le_trans width (le_add_right a (a+(a+one)))) (Valuation.lt_pw hp.andE₁ _)
  exact traceSplit_of_rank_residue hp ((count_pos hh field memP).iffMpr live)
    (count_lt hh field memP sq proper) small
    (stable_projectorAt hp hm iz (characteristic_integral hp iu) high kill)
    (subtract_trans_at hp close transfer)

#print axioms traceSplit_of_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
