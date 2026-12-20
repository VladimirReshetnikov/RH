import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Valuation from a nonzero power

Only the power has to be nonzero. At exponent zero the base does
not enter the computation. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalPrimeFactors

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalPrimeValuation (value nonzero subst_value subst_nonzero value_power value_ratio)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem value_of_power (p x k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (power x k)) :
    Γ ⊢[PRAAx] ZT.eq (value p (power x k)) (ZT.ofNat k*value p x) := by
  ipra_cases (zero_or_succ k) as [hz,hs] with [hp,hn]
  · have h := (value_power p _ zero hp (value_ratio p zero zero hp).andE₁).andE₂
    ipra_rw [power_zero] at h using [subst_value]
    ipra_rw [hz,power_zero] using [subst_power,subst_value,ZT.subst_ofNat,ZT.subst_mul]
    change _ ⊢[PRAAx] ZT.eq (value p RationalGaussianEmbedding.scalarOne) (ZT.ofNat zero*value p x)
    change _ ⊢[PRAAx] ZT.eq (value p RationalGaussianEmbedding.scalarOne)
      (ZT.ofNat zero*value p (RationalPrimeValuation.ratio p zero zero)) at h
    apply ZT.derive
    rw [ZT.toZ_eq h]
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring
  · have e := RationalIntegerNormalization.positive_form (Common.one_le_of_pos hs)
    ipra_rw [e,power_succ] at hn using [subst_power,subst_nonzero]
    exact (value_power p x k hp (factors _ _ hn).andE₂).andE₂

#print axioms value_of_power

end LeanProofs.IPRA.Analysis.RationalPrimeFactors
