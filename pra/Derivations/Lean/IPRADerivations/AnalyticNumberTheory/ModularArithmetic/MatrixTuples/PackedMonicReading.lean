import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReadingStep

/-! # Reading a cleared block polynomial by scalar Horner evaluation

At each truncation the weighted Horner prefix and the evaluation
of the processed lower terms add up to the full polynomial, modulo
the precision of the chosen row. At the last step the prefix is
exactly the leading term. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24800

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

open RationalBlockTriangular (zeroMat)
open RationalMatrixDistributivity (scaleMat_add)
open RationalSplitColumn (inject readRow)

theorem lowerReading_zero (s K C m h u L : PTm n) :
    Γ ⊢[PRAAx] matEq (lowerReading s K C m h u L zero) (zeroMat m m) m m :=
  ipra_chain matEq_trans [rationalEvaluation_congr m h u L (scaled_lower_zero s K C m h),
    matMul_congr_left (inject m h u) m (m*h) m (matMul_zero_right m (m*h) (m*h) (readRow m h L)),
    matMul_zero_left _ _ _ _]

theorem reading_prefix (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (ic : Γ ⊢[PRAAx] integralRect p (scaleMat s C (d*h) (one*h)) (d*h) (one*h))
    (hj : Γ ⊢[PRAAx] le j d) :
    let y := scaledReading s C d h u L
    let V := rationalEvaluation m h u L K
    Γ ⊢[PRAAx] modAt p k (scalarHorner blockReading V m d y (succ d))
      (matAdd (lowerReading s K C m h u L j) (weightedPrefix blockReading V m d y j) m m) m m := by
  dsimp only
  ipra_binduct_upto j using [subst_modAt,subst_scalarHorner,subst_rationalEvaluation,
    subst_scaledReading,subst_matAdd,subst_lowerReading,subst_weightedPrefix]
  · exact eqAt hp (matEq_symm (matEq_trans (matAdd_congr_matEq (lowerReading_zero _ _ _ _ _ _ _)
      (weightedPrefix_zero _ _ _ _ _)) (matAdd_zero_left _ _ _)))
  ipra_step [ih,hi] with [hp,hk,alg,row,ik,mem,ic,hj] using [Fermat.subst_prime,
    subst_isCommRatAlg,subst_unitBasisEigenrow,subst_integralRect,subst_isBlockAlgMat,
    subst_scaleMat,subst_modAt,subst_scalarHorner,subst_rationalEvaluation,
    subst_scaledReading,subst_matAdd,subst_lowerReading,subst_weightedPrefix]
  exact transAt hp ih (reading_step hp hk alg row ik mem ic (lt_of_lt_of_le hi hj))

theorem rationalEvaluation_monic (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (ic : Γ ⊢[PRAAx] integralRect p (scaleMat s C (d*h) (one*h)) (d*h) (one*h))
    (hs : Γ ⊢[PRAAx] RationalDeterminantPrimeIntegral.integral p s) :
    let y := scaledReading s C d h u L
    let V := rationalEvaluation m h u L K
    Γ ⊢[PRAAx] modAt p k (scalarHorner blockReading V m d y (succ d))
      (rationalEvaluation m h u L (scaleMat s (monic K C m h d) (m*h) (m*h))) m m := by
  have last := weightedPrefix_last (Γ := Γ) blockReading (rationalEvaluation m h u L K) m d
    (scaledReading s C d h u L)
  unfold scaledReading at last
  ipra_rw [blockReading_leading] at last using [subst_matEq,subst_scaleMat]
  have lead := transAt hp (eqAt hp last) (rationalEvaluation_scaled_power d hp hk alg row ik mem hs)
  refine transAt hp (reading_prefix hp hk alg row ik mem ic (le_refl d)) ?_
  refine transAt hp (addAt hp (eqAt hp (matEq_refl _ _ _)) lead) (eqAt hp ?_)
  exact matEq_symm (ipra_chain matEq_trans [rationalEvaluation_congr m h u L
    (scaleMat_add s (power K (m*h) d) (RationalBlockKrylov.lower K C m h d) (m*h) (m*h)),
    rationalEvaluation_add _ _ _ _ _ _,matAdd_comm _ _ _ _])

#print axioms lowerReading_zero
#print axioms reading_prefix
#print axioms rationalEvaluation_monic

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
