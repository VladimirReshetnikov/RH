import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiMomentDescent
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrimitiveMultiplier

/-! # A common annihilator for all prime powers

For each prime, vanishing of the translated moments implies divisibility
of the scaled two-point test at that same precision. This includes p = 2
and the primes dividing N. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right coprime_mul_right)
open SignedUnitPermutation (supported)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N c e p k : PTm n}

private theorem at_product (y : ZB) (z k : PTm n)
    (support : Γ ⊢[PRAAx] supported y N z)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (up : Γ ⊢[PRAAx] gcd c p ≐ one)
    (h : Γ ⊢[PRAAx] vanishes y N (p*pw p k) c e p z) :
    Γ ⊢[PRAAx] dvd (p*pw p k) (zabs (ZT.ofNat (amplitude N c e) * test y N e z)) := by
  have hp' := le_trans Common.one_le_two hp.andE₁
  have low := coprime_pow_right up k
  have high := coprime_mul_right up low
  have hm := pw_one_le hp' k
  have power : Γ ⊢[PRAAx] p*pw p k ≐ pw p (succ k) :=
    (mul_comm _ _).eqTrans (pw_succ _ _).eqSymm
  ipra_cases (eq_or_ne (rem N p) zero) as [div,off] with [support,large,he,hp,hc,pos,high,h,hm,low,power]
  · exact ramified_vanishing y z support large he hp.andE₁ div
      (Common.one_le_mul _ _ (le_trans Common.one_le_two hp.andE₁) hm)
      (dvd_of_multiple (.eqRefl _)) hc pos high h
  · exact coprime_vanishing y z support large he hp.andE₁ (Gcd.coprime_symm (gcd_prime hp off))
      hm power hc pos high low h

theorem prime_power_vanishing (y : ZB) (z k : PTm n)
    (support : Γ ⊢[PRAAx] supported y N z)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (up : Γ ⊢[PRAAx] gcd c p ≐ one)
    (h : Γ ⊢[PRAAx] vanishes y N (pw p k) c e p z) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (amplitude N c e) * test y N e z)) := by
  ipra_cases (zero_or_succ k) as [initial,later] with [support,large,he,hp,hc,pos,up,h]
  · exact dvd_congr_left ((congrAp2 powF initial (.eqRefl _)).eqTrans (pw_zero _)).eqSymm
      (dvd_of_multiple (one_mul _).eqSymm)
  · have power := (congrAp2 powF later (.eqRefl p)).eqTrans ((pw_succ _ _).eqTrans (mul_comm _ _))
    refine dvd_congr_left power.eqSymm (at_product y z (pred k) support large he hp hc pos up ?_)
    ipra_rw [power.eqSymm] using [subst_vanishes]
    exact h

#print axioms prime_power_vanishing

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
