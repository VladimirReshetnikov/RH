import IPRADerivations.Combinatorics.NewtonBernoulliReflectionSum
import IPRADerivations.Combinatorics.NewtonBernoulliCoefficient

/-! # Reflection of the integer Newton coefficients

In the expansion of the reflected power sum the correction of
degree k is multiplied by mN. After clearing the factorial, the
degree-k sum itself carries a factor of m. Thus only the reflected
degree-(k+1) term contributes to the linear coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Algebra.IntegerLinearTerm (expansion)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.IntOrder (zabs)
open BellPascalInversion (ev od)
open BinomialLinear (sign subst_sign sign_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N a k : PTm n}

private theorem lower_degree (N k a m : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ (succ k)) * powerSum N k a m))
      (ZT.ofNat (succ (succ k)) * expansion m (beta N k a) (remainder N k a m)) := by
  ipra_lc [fact] 𝔞 (powerSum N k a m) * natEq (fact_succ (Γ := Γ) (succ k) zero) +
    𝔞 (succ (succ k)) * ZT.toZ_eq (powerSum_expansion (Γ := Γ) N k a m)

private theorem reflected_expansion (k m : PTm n) (ha : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] ZT.eq
      (expansion m (beta N (succ k) (monus N a)) (remainder N (succ k) (monus N a) m))
      (expansion m (sign (succ k) * beta N (succ k) a)
        (sign (succ k) * remainder N (succ k) a m +
          sign k * ZT.ofNat (succ k * succ (succ k) * N) *
            (beta N k a + ZT.ofNat m * remainder N k a m) +
          ZT.ofNat (fact (succ (succ k)) * N * N) * reflectionSum N k a m m)) := by
  ipra_zlc [expansion]
    𝔞 (fact (succ (succ k))) * powerSum_reflect k m ha -
    powerSum_expansion (Γ := Γ) N (succ k) (monus N a) m +
    ZT.toZ Γ (sign (succ k)) * powerSum_expansion (Γ := Γ) N (succ k) a m +
    ZT.toZ Γ (sign k) * 𝔞 (succ k * (m*N)) * lower_degree (Γ := Γ) N k a m

/-- The successor case includes degree one. -/
theorem reflection (k : PTm n) (ha : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] ZT.eq (beta N (succ k) (monus N a)) (sign (succ k) * beta N (succ k) a) := by
  let d := beta N (succ k) (monus N a) - sign (succ k) * beta N (succ k) a
  exact Algebra.IntegerLinearTerm.unique (le_refl (succ (zabs d)))
    (reflected_expansion k (succ (zabs d)) ha)

theorem beta_zero (N a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (beta N zero a) (ZT.ofNat one) := by
  have unit : Γ ⊢[PRAAx] multiplier (zero : PTm n) zero ≐ one := by
    ipra_lc [fact] natEq (multiplier_exact (Γ := Γ) (le_refl zero)) +
      natEq (fact_succ (Γ := Γ) zero zero) + natEq (fact_zero (Γ := Γ) zero)
  change Γ ⊢[PRAAx] ZT.eq (betaSum N zero a (succ zero)) (ZT.ofNat one)
  ipra_lc ZT.toZ_eq (betaSum_succ (Γ := Γ) N zero a zero) +
    ZT.toZ_eq (betaSum_zero (Γ := Γ) N zero a) + natEq unit +
    𝔞 (multiplier zero zero) * (ZT.toZ_eq (signedRow_zero (Γ := Γ) N zero a) + natEq (pw_zero (Γ := Γ) a))

theorem reflection_degree (k : PTm n) (ha : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] ZT.eq (beta N k (monus N a)) (sign k * beta N k a) := by
  have base : Γ ⊢[PRAAx] ZT.eq (beta N zero (monus N a)) (sign zero * beta N zero a) := by
    ipra_zlc beta_zero (Γ := Γ) N (monus N a) - beta_zero (Γ := Γ) N a -
      ZT.toZ Γ (beta N zero a) * sign_zero (Γ := Γ)
  ipra_cases (zero_or_succ k) as [hz,hs] with [ha,base]
  · ipra_rw [hz] using [subst_beta,subst_sign]
    exact base
  · ipra_rw [hs] using [subst_beta,subst_sign]
    exact reflection _ ha

theorem reflection_even (ha : Γ ⊢[PRAAx] le a N) (hp : Γ ⊢[PRAAx] par k ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq (beta N k (monus N a)) (beta N k a) := by
  have h := (congrMonus (.eqRefl one) hp).eqTrans monus_one_zero
  ipra_lc [sign,ev,od] ZT.toZ_eq (reflection_degree k ha) +
    ZT.toZ Γ (beta N k a) * (natEq h - natEq hp)

theorem reflection_odd (ha : Γ ⊢[PRAAx] le a N) (hp : Γ ⊢[PRAAx] par k ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (beta N k (monus N a)) (-(beta N k a)) := by
  have h := (congrMonus (.eqRefl one) hp).eqTrans monus_one_one
  ipra_lc [sign,ev,od] ZT.toZ_eq (reflection_degree k ha) +
    ZT.toZ Γ (beta N k a) * (natEq h - natEq hp)

#print axioms reflection
#print axioms beta_zero
#print axioms reflection_degree
#print axioms reflection_even
#print axioms reflection_odd

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
