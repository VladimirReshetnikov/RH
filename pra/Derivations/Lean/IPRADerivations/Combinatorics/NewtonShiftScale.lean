import IPRADerivations.Combinatorics.GuardedBinomial
import IPRADerivations.Combinatorics.NewtonBernoulliShift
import IPRADerivations.Core.Chain

/-! # Scaling the Newton shift to the ordinary binomial transform

At degree k+1 the scale is (k+1)(k+2)!. Separating the constant
term leaves the guarded binomial coefficients of degree k. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (factorial_positive)
open Vandermonde (gb gb_eq_binom binom_weight_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i k : PTm n}

def shiftScale (k : PTm n) := succ k * fact (succ (succ k))
ipra_subst shiftScale [fact]

theorem shiftScale_pos (k : PTm n) : Γ ⊢[PRAAx] le one (shiftScale k) :=
  Common.one_le_mul _ _ (Common.one_le_succ k) (factorial_positive _)

private theorem factorial_one : Γ ⊢[PRAAx] fact (one : PTm n) ≐ one :=
  ipra_chain [fact_succ zero zero, Common.mul_one_right _, fact_zero zero]

theorem shiftScale_zero : Γ ⊢[PRAAx] shiftScale (zero : PTm n) ≐ two :=
  ipra_chain [one_mul (fact two), fact_succ one zero, congrMul factorial_one (.eqRefl two), one_mul two]

theorem shiftWeight_zero (k : PTm n) :
    Γ ⊢[PRAAx] shiftWeight k zero ≐ fact (succ k) :=
  ipra_chain [← Common.mul_one_right (shiftWeight k zero), congrMul (.eqRefl _) factorial_one.eqSymm,
    ← shiftWeight_exact (zero_le k), congrMul (.eqRefl _) (BinomialIdentities.binom_zero' k),
    Common.mul_one_right _]

theorem shiftScale_weight (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] shiftScale i * shiftWeight (succ k) (succ i) ≐ shiftScale k * gb k i := by
  have weighted := (binom_weight_succ hi).eqTrans (congrMul (.eqRefl _) (gb_eq_binom hi).eqSymm)
  ipra_lc [shiftScale] 𝔞 (fact (succ (succ k))) * natEq weighted -
    𝔞 (succ i) * natEq (shiftWeight_exact (Order.succ_le_succ hi))

#print axioms shiftScale_pos
#print axioms shiftScale_zero
#print axioms shiftWeight_zero
#print axioms shiftScale_weight

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
