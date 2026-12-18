import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors
import IPRADerivations.Core.LinearCombination

/-! # Local bounds for the reciprocal proportionality factor

Given a = ρ Q b, integral Q may be discarded in a lower bound for
ν(M/ρ). If the upper bound for ν(a) includes ν(c uʳ), choose
M = m c Rʳ. This cancels c and leaves the cost of R/u per copy. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalProportionalRatios

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (divide)
open RationalPrimeFactors (values factors)
open RationalPrimeValuation (nonzero value value_multiply value_power)
open RationalPrimeValuationOrder (atLeast_zero_of_integral value_divide)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a b ρ Q M m c R r u : PTm n}

def compensation (m c R r : PTm n) := multiply m (multiply c (power R r))

ipra_subst compensation [subst_multiply,subst_power]

theorem compensation_value (r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] nonzero m) (hc : Γ ⊢[PRAAx] nonzero c) (hr : Γ ⊢[PRAAx] nonzero R) :
    let M := compensation m c R r
    Γ ⊢[PRAAx] nonzero M ⋏ ZT.eq (value p M)
      (value p m + value p c + ZT.ofNat r * value p R) := by
  have v := value_power p R r hp hr
  have w := value_multiply p _ _ hp hc v.andE₁
  have z := value_multiply p _ _ hp hm w.andE₁
  refine .andI z.andE₁ (ZT.derive ?_)
  rw [compensation,ZT.toZ_eq z.andE₂,ZT.toZ_add,ZT.toZ_eq w.andE₂,ZT.toZ_add,
    ZT.toZ_eq v.andE₂,ZT.toZ_add,ZT.toZ_add,_root_.add_assoc]

variable (hp : Γ ⊢[PRAAx] prime p)
  (h : Γ ⊢[PRAAx] nonzero a)
  (e : Γ ⊢[PRAAx] rationalEq a (multiply ρ (multiply Q b)))
  (hq : Γ ⊢[PRAAx] integral p Q)

include hp h e hq

theorem inverse_floor (hm : Γ ⊢[PRAAx] nonzero M) :
    Γ ⊢[PRAAx] nonzero ρ ⋏ nonzero b ⋏
      zle (value p (multiply M b) - value p a) (value p (divide M ρ)) := by
  have x := values p _ _ _ hp h e
  have y := factors _ _ x.andE₂.andE₁
  have z := value_multiply p _ _ hp y.andE₁ y.andE₂
  have q := (atLeast_zero_of_integral hp hq).impE y.andE₁
  have t := value_multiply p _ _ hp hm y.andE₂
  have d := value_divide p _ _ hp hm x.andE₁
  refine .andI x.andE₁ (.andI y.andE₂ ?_)
  ipra_zle zsl q with ZT.toZ_eq d.andE₂ + ZT.toZ_eq x.andE₂.andE₂ + ZT.toZ_eq z.andE₂ -
    ZT.toZ_eq t.andE₂

theorem compensated_floor {t : ZT n}
    (hm : Γ ⊢[PRAAx] nonzero m) (hc : Γ ⊢[PRAAx] nonzero c)
    (hr : Γ ⊢[PRAAx] nonzero R) (hu : Γ ⊢[PRAAx] nonzero u)
    (bound : Γ ⊢[PRAAx] zle (value p a) (value p (multiply c (power u r)) + t)) :
    let M := compensation m c R r
    Γ ⊢[PRAAx] nonzero ρ ⋏ nonzero M ⋏
      zle (value p (multiply m b) + ZT.ofNat r * value p (divide R u) - t)
        (value p (divide M ρ)) := by
  have z := compensation_value r hp hm hc hr
  have f := inverse_floor hp h e hq z.andE₁
  have y := value_multiply p _ _ hp z.andE₁ f.andE₂.andE₁
  have v := value_multiply p _ _ hp hm f.andE₂.andE₁
  have d := value_divide p _ _ hp hr hu
  have a := value_power p u r hp hu
  have w := value_multiply p _ _ hp hc a.andE₁
  refine .andI f.andE₁ (.andI z.andE₁ ?_)
  ipra_zle zsl f.andE₂.andE₂ + zsl bound with ZT.toZ_eq y.andE₂ + ZT.toZ_eq z.andE₂ -
    ZT.toZ_eq v.andE₂ - 𝔞 r * ZT.toZ_eq d.andE₂ - ZT.toZ_eq w.andE₂ - ZT.toZ_eq a.andE₂

#print axioms compensation_value
#print axioms inverse_floor
#print axioms compensated_floor

end LeanProofs.IPRA.Analysis.RationalProportionalRatios
