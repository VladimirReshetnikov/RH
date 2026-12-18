import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDifferenceFrobenius

/-! # Powers of a complementary matrix factor

Suppose S and T commute and ST vanishes modulo p. If T is congruent
to S^r A modulo p, then every entry of T^(r+1) is divisible by p^r.
No commutation hypothesis on A is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (power subst_power power_succ power_add power_product power_integral
  commutes subst_commutes commute_power flip)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S T A m r k : PTm n}

theorem paired_powers (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] integralRect p S m m) (t : Γ ⊢[PRAAx] integralRect p T m m)
    (c : Γ ⊢[PRAAx] commutes S T m)
    (b : Γ ⊢[PRAAx] bound p (matMul S T m m m) m m (ZT.ofNat one))
    (hk : Γ ⊢[PRAAx] le k r) :
    Γ ⊢[PRAAx] bound p (matMul (power T m k) (power S m r) m m m) m m (ZT.ofNat k) := by
  let W := matMul T S m m m
  have nil : Γ ⊢[PRAAx] nilpotentAt p W m one := .andI
    (integralRect_matMul _ _ _ _ _ _ hp t s)
    (of_equal hp (matEq_trans (power_one _ _) (flip c)) b)
  have h := power_bound k hp nil
  ipra_rw [mul_comm k one,one_mul k] at h using [subst_bound,subst_power]
  have pair := of_equal hp (matEq_symm (power_product k (matEq_refl W m m) (flip c))) h
  ipra_rw [eq_add_of_le hk] using [subst_bound,subst_matMul,subst_power]
  refine of_equal hp (matMul_congr_right _ _ _ _ (power_add _ _ _ _)) ?_
  exact of_equal hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (integral_right hp pair (power_integral _ _ _ _ hp s))

theorem complement_step (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] integralRect p S m m) (t : Γ ⊢[PRAAx] integralRect p T m m)
    (a : Γ ⊢[PRAAx] integralRect p A m m) (c : Γ ⊢[PRAAx] commutes S T m)
    (b : Γ ⊢[PRAAx] bound p (matMul S T m m m) m m (ZT.ofNat one))
    (f : Γ ⊢[PRAAx] sameMod p T (matMul (power S m r) A m m m) m m)
    (hk : Γ ⊢[PRAAx] lt k r) (ih : Γ ⊢[PRAAx] bound p (power T m (succ k)) m m (ZT.ofNat k)) :
    Γ ⊢[PRAAx] bound p (power T m (succ (succ k))) m m (ZT.ofNat (succ k)) := by
  have pair := paired_powers hp s t c b (show Γ ⊢[PRAAx] le (succ k) r from hk)
  ipra_rw [power_succ T m (succ k)] using [subst_bound]
  refine of_equal hp (commute_power _ (matEq_refl _ _ _)) (from_difference hp ?_
    (of_equal hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (integral_right hp pair a)))
  exact of_equal hp (matEq_symm (matMul_sub_right _ _ _ _ _ _))
    (change_bound (congrAdd (succ_eq_add_one _) (zero_add zero)) (product hp ih f))

theorem complement_powers (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] integralRect p S m m) (t : Γ ⊢[PRAAx] integralRect p T m m)
    (a : Γ ⊢[PRAAx] integralRect p A m m) (c : Γ ⊢[PRAAx] commutes S T m)
    (b : Γ ⊢[PRAAx] bound p (matMul S T m m m) m m (ZT.ofNat one))
    (f : Γ ⊢[PRAAx] sameMod p T (matMul (power S m r) A m m m) m m) :
    Γ ⊢[PRAAx] bound p (power T m (succ r)) m m (ZT.ofNat r) := by
  ipra_binduct_upto r using [subst_bound,subst_power]
  · exact of_equal hp (power_one _ _) (of_integral hp t)
  · ipra_step [ih,hk] with [hp,s,t,a,c,b,f] using [subst_prime,subst_integralRect,
      subst_commutes,subst_bound,subst_matMul,subst_power,subst_sameMod]
    exact complement_step hp s t a c b f hk ih

#print axioms paired_powers
#print axioms complement_powers

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
