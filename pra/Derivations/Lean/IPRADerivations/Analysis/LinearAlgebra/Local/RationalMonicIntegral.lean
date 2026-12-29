import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockReading
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixIntegralityTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockMonic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIntegral

/-! # Clearing a monic block polynomial by scaling its coefficient column

Append one cleared block at a time to the sum of lower powers.
The lower terms need only the cleared column to be integral.
The leading term additionally needs an integral scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1170000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.Analysis.RationalBlockKrylov

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockSchur (blk)
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq matMul_zero_right)
open RationalCyclicAction (power power_integral)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_eq_mul_left)
open RationalSplitColumn (integral_blockMetric_blk blockMetric_blk_scaleMat)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s K C m h d j : PTm n}

theorem scaled_lower_zero (s K C m h : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (lower K C m h zero) (m*h) (m*h))
      (zeroMat (m*h) (m*h)) (m*h) (m*h) :=
  ipra_chain matEq_trans [scaleMat_congr_matEq (rationalEq_refl s) (lower_zero K C m h),
    scaleMat_eq_mul_left _ _ _ _,matMul_zero_right _ _ _ _]

theorem scaled_lower_succ (s K C m h : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    let b := m*h
    let D := blockMetric (blk (scaleMat s C (d*h) (one*h)) j zero h) m h
    Γ ⊢[PRAAx] matEq (scaleMat s (lower K C m h (succ j)) b b)
      (matAdd (scaleMat s (lower K C m h j) b b) (matMul (power K b j) D b b b) b b) b b := by
  intro b D
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) (lower_succ K C m h j))
    (matEq_trans (scaleMat_add _ _ _ _ _) (matAdd_congr_matEq (matEq_refl _ _ _) ?_))
  exact matEq_trans (matEq_symm (scaleMat_mul_left _ _ _ _ _ _))
    (matMul_congr_right (power K b j) b b b (matEq_symm (blockMetric_blk_scaleMat s C m h hj)))

theorem scaled_lower_integral (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h))
    (ic : Γ ⊢[PRAAx] integralRect p (scaleMat s C (d*h) (one*h)) (d*h) (one*h))
    (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] integralRect p (scaleMat s (lower K C m h j) (m*h) (m*h)) (m*h) (m*h) := by
  ipra_binduct_upto j using [subst_integralRect,subst_scaleMat,subst_lower]
  · ipra_mat_integral using scaled_lower_zero s K C m h
  ipra_step [ih,hi] with [hp,ik,ic,hj] using [subst_prime,subst_integralRect,subst_scaleMat,subst_lower]
  ipra_scope i _ _ shifting [s,K,C,m,h]
  have low := lt_of_lt_of_le hi hj
  have e := scaled_lower_succ s' K' C' m' h' low
  exact integralRect_congr_matEq _ _ _ _ _ hp (RationalMatrixScaling.wellFormedRect_scaleMat _ _ _ _) e
    (RationalBlockTriangular.integralRect_matAdd _ _ _ _ _ hp ih (integralRect_matMul _ _ _ _ _ _ hp
      (power_integral _ _ _ i hp ik) (integral_blockMetric_blk _ hp ic low)))

theorem scaled_monic_integral (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h))
    (hs : Γ ⊢[PRAAx] integral p s)
    (ic : Γ ⊢[PRAAx] integralRect p (scaleMat s C (d*h) (one*h)) (d*h) (one*h)) :
    Γ ⊢[PRAAx] integralRect p (scaleMat s (monic K C m h d) (m*h) (m*h)) (m*h) (m*h) := by
  unfold monic
  ipra_mat_integral [power_integral p K (m*h) d hp ik,scaled_lower_integral hp ik ic (le_refl d)]
    using scaleMat_add s (power K (m*h) d) (lower K C m h d) (m*h) (m*h)

#print axioms scaled_lower_zero
#print axioms scaled_lower_succ
#print axioms scaled_lower_integral
#print axioms scaled_monic_integral

end LeanProofs.IPRA.Analysis.RationalBlockKrylov
