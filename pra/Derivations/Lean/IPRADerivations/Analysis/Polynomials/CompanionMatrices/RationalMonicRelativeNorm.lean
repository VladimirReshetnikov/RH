import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicNormLower
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NonzeroPower

/-! # Comparing a norm after extending the coefficient field

An element of a smaller field acquires the relative-degree power
of its norm. Local divisibility in the larger monic ring therefore
gives a lower bound at the original degree.
-/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalMonicBasisTest

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (reciprocal rationalEq_symm rationalEq_recode multiply_one_left)
open RationalIntegralBuffers (coefficients)
open RationalMonicScalarNorm (norm)
open RationalPrimeFactors (value_of_power)
open RationalPrimeValuation (nonzero subst_nonzero value congr_value)
open RationalScalarPowerGaussianEmbedding (power subst_power power_succ power_zero)
open RationalScalarRows (rows shaped)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c F G V m d : PTm n}

def relative (A V d : PTm n) := nonzero A ⋏ rationalEq A (power V d)
ipra_subst relative [subst_nonzero,subst_rationalEq,subst_power]

theorem relative_one (h : Γ ⊢[PRAAx] nonzero V) : Γ ⊢[PRAAx] relative V V one := by
  refine .andI h ?_
  unfold one
  ipra_rw [power_succ V zero,power_zero V,multiply_one_left V]
    using [subst_rationalEq,RationalArithmetic.subst_multiply]
  exact rationalEq_symm (rationalEq_recode _)

theorem relative_value (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] relative G V d) :
    Γ ⊢[PRAAx] ZT.eq (value p G) (ZT.ofNat d*value p V) := by
  have read := congr_value _ _ _ hp h.andE₁ (rationalEq_symm h.andE₂)
  ipra_lc ZT.toZ_eq (value_of_power _ _ _ hp read.andE₁) - ZT.toZ_eq read.andE₂

theorem relative_lower (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] nonzero c)
    (hn : Γ ⊢[PRAAx] relative (norm (rows F (d*m)) (rows G (d*m)) (d*m)) V d)
    (f : Γ ⊢[PRAAx] coefficients p F (d*m))
    (g : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p (reciprocal c) G (d*m)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat m*value p c) (value p V) := by
  have h := lower hp (Common.one_le_mul _ _ hd hm) hc hn.andE₁ f g
  apply PolynomialBisection.zle_scale_cancel hd
  ipra_zle zsl h with -ZT.toZ_eq (relative_value hp hn)

#print axioms relative_one
#print axioms relative_value
#print axioms relative_lower

end LeanProofs.IPRA.Analysis.RationalMonicBasisTest
