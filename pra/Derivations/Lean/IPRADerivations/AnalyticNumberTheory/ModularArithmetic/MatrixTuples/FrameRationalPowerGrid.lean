import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldPower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameResidualReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationReading

/-! # Excluding a field power by the original local action

The local comparison and the residue path refer to A alone.
A hypothetical shift Z determines the precision to request. Its
scalar evaluation and the primitive pair used to test the path are
constructed inside the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isRatField isRatField_comm)
open RationalCharacteristicVariation (fieldPowerGrid blockTranslate blockTranslate_mem
  fieldPower_nilpotent)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power)
open RationalMatrixAlgebra (matEq)
open RationalMatrixValuation (primitive_clearing)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation scalarEvaluation)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p E u h A Z m L l U V W i x k B D R : PTm n}

theorem reading_power_ne_zero (j : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (hz : Γ ⊢[PRAAx] inRegAlg E u h Z)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (row : let a := readPrecision p (blockTranslate A Z m h) (m*h) j l
      Γ ⊢[PRAAx] unitBasisEigenrow p a E u h L)
    (read : let a := readPrecision p (blockTranslate A Z m h) (m*h) j l
      Γ ⊢[PRAAx] rationalReading p a m (rationalEvaluation m h u L A) l U V W)
    (path : Γ ⊢[PRAAx] pathReduction F p m i x k B D R W) :
    Γ ⊢[PRAAx] neg (matEq (power (blockTranslate A Z m h) (m*h) j)
      (zeroMat (m*h) (m*h)) (m*h) (m*h)) := by
  have pos := readPrecision_pos (Γ := Γ) p (blockTranslate A Z m h) (m*h) j l
  have reading := reading_translate A Z j hp row.andE₁ row.andE₂.andE₁ read
  have proj := evaluation_projection hp alg (blockTranslate_mem ha hz) row reading
  have nz := pathReduction_nonzero j hp pos hm hi read.andE₂.andE₂.andE₁ path
    (primitive_clearing (scalarEvaluation h u L Z) hp pos)
  ipra_enter [nil] with [hp,nz,proj]
  exact nz.impE (clearedProjection_nilpotent hp proj nil)

theorem reading_no_fieldPowerGrid (field : Γ ⊢[PRAAx] isRatField E u h)
    (hh : Γ ⊢[PRAAx] le one h) (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (hz : Γ ⊢[PRAAx] inRegAlg E u h Z)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (row : let a := readPrecision p (blockTranslate A Z m h) (m*h) (m*h) l
      Γ ⊢[PRAAx] unitBasisEigenrow p a E u h L)
    (read : let a := readPrecision p (blockTranslate A Z m h) (m*h) (m*h) l
      Γ ⊢[PRAAx] rationalReading p a m (rationalEvaluation m h u L A) l U V W)
    (path : Γ ⊢[PRAAx] pathReduction F p m i x k B D R W) :
    Γ ⊢[PRAAx] neg (fieldPowerGrid A Z m h) := by
  have nz := reading_power_ne_zero (m*h) (isRatField_comm field) ha hz hp hm hi row read path
  ipra_enter [grid] with [nz,field,hh,ha,hz]
  exact nz.impE (fieldPower_nilpotent field hh ha hz grid)

#print axioms reading_power_ne_zero
#print axioms reading_no_fieldPowerGrid

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
