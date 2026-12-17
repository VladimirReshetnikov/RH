import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProjectionApproximation

/-! # Lift a factorization of p and a nilpotence bound to a tensor product -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalDivision (rationalEq_refl)
open RationalKroneckerProduct (matKron_congr_matEq matKron_id matKron_scale_left integralRect_matKron)
open RationalLocalInversion (scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S T h d : PTm n}

theorem leftTensor_power (T h k d : PTm n) :
    Γ ⊢[PRAAx] matEq (power (leftTensor T h k) (h*k) d)
      (leftTensor (power T h d) h k) (h*k) (h*k) := by
  ipra_binduct d using [subst_matEq,subst_power,subst_leftTensor]
  · ipra_rw [power_zero,power_zero] using [subst_matEq,subst_leftTensor]
    exact matEq_symm (matKron_id _ _)
  · ipra_step [ih] using [subst_matEq,subst_power,subst_leftTensor]
    ipra_rw [power_succ,power_succ] using [subst_matEq,subst_leftTensor]
    exact matEq_trans (matMul_congr_right _ _ _ _ ih) (leftTensor_mul _ _ _ _)

theorem leftTensor_prime (k : PTm n) (st : Γ ⊢[PRAAx] primeMultiple p S T h) :
    Γ ⊢[PRAAx] primeMultiple p (leftTensor S h k) (leftTensor T h k) (h*k) :=
  matEq_trans (leftTensor_mul _ _ _ _) (matEq_trans (matKron_congr_matEq st (matEq_refl _ _ _))
    (matEq_trans (matKron_scale_left _ _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matKron_id _ _))))

theorem leftTensor_nilpotent (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (nil : Γ ⊢[PRAAx] nilpotentAt p T h d) :
    Γ ⊢[PRAAx] nilpotentAt p (leftTensor T h k) (h*k) d := by
  have id := integralRect_identityMat p k hp
  exact .andI (integralRect_matKron _ _ _ _ _ _ _ hp nil.andE₁ id)
    (of_equal hp (leftTensor_power _ _ _ _) (tensor_zero_right hp nil.andE₂ (of_integral hp id)))

#print axioms leftTensor_prime
#print axioms leftTensor_nilpotent

end LeanProofs.IPRA.Analysis.RationalMetricGraph
