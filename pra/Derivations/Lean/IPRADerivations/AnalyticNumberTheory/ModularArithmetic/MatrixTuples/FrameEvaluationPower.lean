import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameProjectedPower

/-! # The field power obstruction from a normalized row on the field basis

The projection and its section are constructed in the proof.
The evaluation row and the change of basis must be available at the
computed precision. Only the reduction of the resulting action has
to match the primitive linear combination on the raising path. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 25500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isRatField isRatField_comm)
open RationalCharacteristicVariation (fieldPowerGrid blockTranslate blockTranslate_mem)
open RationalSplitColumn (unitBasisEigenrow)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p E u h A Z m L l U V r s Y i x k B C R : PTm n}

theorem evaluation_no_fieldPowerGrid (field : Γ ⊢[PRAAx] isRatField E u h)
    (hh : Γ ⊢[PRAAx] le one h) (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (hz : Γ ⊢[PRAAx] inRegAlg E u h Z)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (row : let j := readPrecision p (blockTranslate A Z m h) (m*h) (m*h) l
      Γ ⊢[PRAAx] unitBasisEigenrow p j E u h L)
    (reading : Γ ⊢[PRAAx] basisReading p (blockTranslate A Z m h) m h u L (m*h) l U V r Y)
    (path : let Q := pw p (readPrecision p (blockTranslate A Z m h) (m*h) (m*h) l)
      Γ ⊢[PRAAx] primitivePath F Q p m i x k B C R r s Y) :
    Γ ⊢[PRAAx] neg (fieldPowerGrid A Z m h) :=
  no_fieldPowerGrid field hh ha hz hp hm hi
    (evaluation_projection hp (isRatField_comm field) (blockTranslate_mem ha hz) row reading) path

#print axioms evaluation_no_fieldPowerGrid

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
