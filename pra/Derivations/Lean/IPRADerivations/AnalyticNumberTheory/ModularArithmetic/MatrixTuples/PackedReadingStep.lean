import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationPowers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluatedAffine
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedHorner
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReadingCoefficients
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonicIntegral

/-! # Reading a block polynomial one term at a time

Each step replaces the lowest remaining monomial in a weighted
Horner prefix by its block evaluation. The matrix of coefficients
is scaled before reading, so the unscaled coefficients may have
denominators at the chosen prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1130000
set_option maxRecDepth 25300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockKrylov (monic scaled_lower_zero scaled_lower_succ)
open RationalBlockSchur (blk)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc
  matAdd_zero_left matMul_zero_left matMul_zero_right matAdd_comm)
open RationalCyclicAction (power)
open RationalMatrixAlgebra
open RationalMatrixHorner (weightedPrefix subst_weightedPrefix weightedPrefix_zero
  weightedPrefix_last weightedPrefix_step scalarHorner subst_scalarHorner)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation (modAt subst_modAt transAt eqAt congrAt addAt)
open RationalSplitColumn (unitBasisEigenrow subst_unitBasisEigenrow rationalEvaluation
  subst_rationalEvaluation blockReading blockReading_lower blockReading_leading
  integral_blockMetric_blk evaluation_blockMetric readingArgs subst_readingArgs)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E u h L m K C d j s : PTm n}

def scaledReading (s C d h u L : PTm n) :=
  readingArgs s (scaleMat s C (d*h) (one*h)) d h u L

def lowerReading (s K C m h u L j : PTm n) :=
  rationalEvaluation m h u L (scaleMat s (RationalBlockKrylov.lower K C m h j) (m*h) (m*h))

ipra_subst scaledReading [subst_readingArgs,subst_scaleMat]
ipra_subst lowerReading [subst_rationalEvaluation,subst_scaleMat,RationalBlockKrylov.subst_lower]

theorem lowerReading_step (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (ic : Γ ⊢[PRAAx] integralRect p (scaleMat s C (d*h) (one*h)) (d*h) (one*h))
    (hj : Γ ⊢[PRAAx] lt j d) :
    let y := scaledReading s C d h u L
    let V := rationalEvaluation m h u L K
    Γ ⊢[PRAAx] modAt p k
      (matAdd (lowerReading s K C m h u L j)
        (scaleMat (inst2 blockReading (monus d j) y) (power V m j) m m) m m)
      (lowerReading s K C m h u L (succ j)) m m := by
  intro y V
  let Z := blk (scaleMat s C (d*h) (one*h)) j zero h
  have e := evaluation_blockMetric (Γ := Γ) m h u L Z
  have term := rationalEvaluation_power_scalar j hp hk alg row ik
    (integral_blockMetric_blk m hp ic hj) mem (eqAt hp e)
  have co : Γ ⊢[PRAAx] inst2 blockReading (monus d j) y ≐
      RationalSplitColumn.scalarEvaluation h u L Z := blockReading_lower s _ h u L hj
  have f := RationalMatrixScaling.scaleMat_congr_matEq (RationalDivision.rationalEq_of_eq co)
    (matEq_refl (power V m j) m m)
  have q := congrAt hp term f (matEq_refl _ _ _)
  have z := matEq_trans (rationalEvaluation_congr m h u L (scaled_lower_succ s K C m h hj))
    (rationalEvaluation_add _ _ _ _ _ _)
  exact transAt hp (addAt hp (eqAt hp (matEq_refl (lowerReading s K C m h u L j) m m)) q)
    (eqAt hp (matEq_symm z))

theorem reading_step (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (ic : Γ ⊢[PRAAx] integralRect p (scaleMat s C (d*h) (one*h)) (d*h) (one*h))
    (hj : Γ ⊢[PRAAx] lt j d) :
    let y := scaledReading s C d h u L
    let V := rationalEvaluation m h u L K
    Γ ⊢[PRAAx] modAt p k
      (matAdd (lowerReading s K C m h u L j) (weightedPrefix blockReading V m d y j) m m)
      (matAdd (lowerReading s K C m h u L (succ j))
        (weightedPrefix blockReading V m d y (succ j)) m m) m m := by
  intro y V
  have step := lowerReading_step hp hk alg row ik mem ic hj
  have split := matAdd_congr_matEq (matEq_refl (lowerReading s K C m h u L j) m m)
    (weightedPrefix_step (Γ := Γ) blockReading V m y hj)
  exact transAt hp (eqAt hp (matEq_trans split (matEq_symm (matAdd_assoc _ _ _ _ _))))
    (addAt hp step (eqAt hp (matEq_refl (weightedPrefix blockReading V m d y (succ j)) m m)))

#print axioms lowerReading_step
#print axioms reading_step

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
