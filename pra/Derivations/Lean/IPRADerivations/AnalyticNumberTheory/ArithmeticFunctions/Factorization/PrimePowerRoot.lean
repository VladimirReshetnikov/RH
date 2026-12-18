import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalScaleValuation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerMaximum

/-! # Extract a power divisor over the primes below a cutoff

At each tested prime, divide the valuation of the input integer
by the same positive integer k, rounding down. The kth power of
the resulting product divides the input. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerRoot

open_ipra
open LeanProofs.IPRA.Analysis.RationalScaleValuation (val_power)
open LeanProofs.IPRA.Analysis.RationalNonnegativePowerOrder (natural_power_order_reflect)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open BinomialLcm (PE PE_pos val_PE inst2_XE dvd_of_all_val_le)
open FactorVector (subst_val)
open Primes (prime)
open Totatives (sg_le)
open Valuation (val isP_of_prime prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p k H X : PTm n}

def exponent : PTm 2 := quo (val (var 0) (fstT (var 1))) (sndT (var 1))

def product (N H k : PTm n) := ap2 (prodF (PE exponent)) N (pairT H k)

ipra_subst product [subst_pairT]

theorem positive (N H k : PTm n) : Γ ⊢[PRAAx] le one (product N H k) :=
  Common.one_le_of_pos (PE_pos _ _ _)

theorem valuation (H k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] val p (product N H k) ≐ quo (val p H) k := by
  have h := val_PE hp exponent N (pairT H k)
  rw [inst2_XE] at h
  have e : Γ ⊢[PRAAx] inst2 exponent p (pairT H k) ≐ quo (val p H) k := by
    rw [inst2,exponent,quo,subst_ap2,subst_val,subst_fstT,subst_sndT]
    exact congrAp2 quoF (ValuationMul.val_congr p (fst_pair H k)) (snd_pair H k)
  exact h.eqTrans ((congrMul ((congrMul (isP_of_prime hp) e).eqTrans (one_mul _))
    (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ hi))).eqTrans (Common.mul_one_right _))

theorem power_dvd (N : PTm n) (hh : Γ ⊢[PRAAx] le one H) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] dvd (pw (product N H k) k) H := by
  refine dvd_of_all_val_le (Common.pos_of_one_le (pw_one_le (positive _ _ _) k))
    (Common.pos_of_one_le hh) ?_
  ipra_enter [on] with [hk] using [subst_val,subst_product,pw]
  ipra_scope p sh Δ shifting [N,H,k]
  have hp := prime_of_isP on
  refine le_congr (val_power _ _ _ hp (positive _ _ _)).eqSymm (.eqRefl _) ?_
  ipra_cases lt_or_le p N' as [hn,late] with [hp,hk]
  · exact le_congr (congrMul (.eqRefl k') (valuation H' k' hp hn)).eqSymm (.eqRefl _)
      (Division.mul_quo_le (Common.pos_of_one_le hk))
  have read := val_PE hp exponent N' (pairT H' k')
  have e := read.eqTrans (mul_eq_zero_of_right (sg_le late))
  exact le_congr (mul_eq_zero_of_right e).eqSymm (.eqRefl _) (zero_le _)

theorem small (N : PTm n) (hh : Γ ⊢[PRAAx] le one H) (hk : Γ ⊢[PRAAx] le one k)
    (bound : Γ ⊢[PRAAx] le H (pw two (X*k))) :
    Γ ⊢[PRAAx] le (product N H k) (pw two X) := by
  have h := dvd_le' (Common.pos_of_one_le (pw_one_le (positive _ _ _) k))
    (power_dvd N hh hk) (Common.pos_of_one_le hh)
  exact natural_power_order_reflect _ _ k hk
    (le_congr (.eqRefl _) (pw_pow _ _ _).eqSymm (le_trans h bound))

#print axioms valuation
#print axioms power_dvd
#print axioms small

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerRoot
