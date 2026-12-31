import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorPrime

/-! # Lift prime factors and nilpotence through the right tensor action -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalDivision (rationalEq_refl)
open RationalKroneckerProduct (matMul_matKron matKron_congr_matEq matKron_id matKron_scale_right
  integralRect_matKron)
open RationalLocalInversion (scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric isCommRatAlg inRegAlg
  algCoords inRegAlg_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S T E F a b m h d : PTm n}

theorem block_mul (S T m h : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockMetric S m h) (blockMetric T m h) (m*h) (m*h) (m*h))
      (blockMetric (matMul S T h h h) m h) (m*h) (m*h) :=
  matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
    (matKron_congr_matEq (matMul_id_left _ _ _) (matEq_refl _ _ _))

theorem block_power (T m h d : PTm n) :
    Γ ⊢[PRAAx] matEq (power (blockMetric T m h) (m*h) d)
      (blockMetric (power T h d) m h) (m*h) (m*h) := by
  ipra_binduct d using [subst_matEq,subst_power,subst_blockMetric]
  · ipra_rw [power_zero,power_zero] using [subst_matEq,subst_blockMetric]
    exact matEq_symm (matKron_id _ _)
  · ipra_step [ih] using [subst_matEq,subst_power,subst_blockMetric]
    ipra_rw [power_succ,power_succ] using [subst_matEq,subst_blockMetric]
    exact matEq_trans (matMul_congr_right _ _ _ _ ih) (block_mul _ _ _ _)

theorem block_prime (m : PTm n) (st : Γ ⊢[PRAAx] primeMultiple p S T h) :
    Γ ⊢[PRAAx] primeMultiple p (blockMetric S m h) (blockMetric T m h) (m*h) :=
  matEq_trans (block_mul _ _ _ _) (matEq_trans (matKron_congr_matEq (matEq_refl _ _ _) st)
    (matEq_trans (matKron_scale_right _ _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matKron_id _ _))))

theorem block_nilpotent (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (nil : Γ ⊢[PRAAx] nilpotentAt p T h d) :
    Γ ⊢[PRAAx] nilpotentAt p (blockMetric T m h) (m*h) d := by
  have id := integralRect_identityMat p m hp
  exact .andI (integralRect_matKron _ _ _ _ _ _ _ hp id nil.andE₁)
    (of_equal hp (block_power _ _ _ _) (tensor_integral_left hp id nil.andE₂))

theorem block_regular (s : Γ ⊢[PRAAx] isCommRatAlg E a m) (t : Γ ⊢[PRAAx] isCommRatAlg F b h)
    (pos : Γ ⊢[PRAAx] le one (m*h)) (rt : Γ ⊢[PRAAx] inRegAlg F b h T) :
    Γ ⊢[PRAAx] inRegAlg (tensorBasis E F m h) (simpleTensor a b m h) (m*h)
      (blockMetric T m h) :=
  inRegAlg_congr_matEq (matKron_congr_matEq (matEq_refl (identityMat m) m m) (matEq_symm rt))
    (right_regular (algCoords T b h) s t pos)

#print axioms block_prime
#print axioms block_nilpotent
#print axioms block_regular

end LeanProofs.IPRA.Analysis.RationalMetricGraph
