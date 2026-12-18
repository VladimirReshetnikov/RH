import IPRADerivations.Analysis.FiniteOperations.FiniteProducts.PowerProducts
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalScaleValuation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerMaximum
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDyadic

/-! # The integer clearing a dyadic loss at each prime

Multiply p to the power floor(c/2^p) over the tested primes.
The product has at most 2c binary digits in the sense of an upper
bound by 2^(2c), independently of the prime cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerDyadic

open_ipra
open LeanProofs.IPRA.Analysis.PowerProducts (prod_le_prod_pw)
open LeanProofs.IPRA.Analysis.RationalScaleValuation (val_power)
open BinomialLcm (PE PE_pos val_PE inst2_PE inst2_XE)
open Primes (prime)
open SignedPrimeHeight (half_quotient)
open Valuation (val isP isP_01 isP_of_prime lt_pw)
open ValuationMul (val_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p c X H : PTm n}

def exponent : PTm 2 := quo (var 1) (pw two (var 0))

def bits : PTm 2 := var 0 * exponent

def product (N c : PTm n) := ap2 (prodF (PE exponent)) N c

ipra_subst product

theorem positive (N c : PTm n) : Γ ⊢[PRAAx] le one (product N c) :=
  Common.one_le_of_pos (PE_pos _ _ _)

theorem valuation (c : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] val p (product N c) ≐ quo c (pw two p) := by
  have h := val_PE hp exponent N c
  rw [inst2_XE] at h
  have e : inst2 exponent p c = quo c (pw two p) := by simp [inst2,exponent]
  rw [e] at h
  exact h.eqTrans ((congrMul ((congrMul (isP_of_prime hp) (.eqRefl _)).eqTrans (one_mul _))
    (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ hi))).eqTrans (Common.mul_one_right _))

private theorem sum_step (i c : PTm n)
    (ih : Γ ⊢[PRAAx] le (ap2 (sumF bits) i c + two*succ i*quo c (pw two i)) (two*c)) :
    Γ ⊢[PRAAx] le (ap2 (sumF bits) (succ i) c +
      two*succ (succ i)*quo c (pw two (succ i))) (two*c) := by
  have h : Γ ⊢[PRAAx] ap2 (sumF bits) (succ i) c ≐
      ap2 (sumF bits) i c + i*quo c (pw two i) := by
    simpa [bits,exponent] using sum_succ (Γ := Γ) bits i c
  refine le_congr (congrAdd h.eqSymm (.eqRefl _)) (.eqRefl _) ?_
  ipra_le sl ih + 𝔞 (succ (succ i))*sl (half_quotient c i)

theorem sum_bits (N c : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF bits) N c + two*succ N*quo c (pw two N)) (two*c) := by
  ipra_induct_upto N using [quo,pw,subst_ap2]
  · have h := Division.quo_le_self (Γ := Γ) (x := c)
      (Common.pos_of_one_le (pw_one_le Common.one_le_two zero))
    ipra_le 2*sl h with natEq (sum_zero bits c)
  ipra_step [ih,_hi] using [quo,pw,subst_ap2]
  exact sum_step _ _ ih

private theorem term (i c : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (PE exponent) i c) (pw two (inst2 bits i c)) := by
  rw [inst2_PE,inst2_XE]
  have b : inst2 bits i c = i*inst2 exponent i c := by simp [inst2,bits]
  rw [b]
  have mask : Γ ⊢[PRAAx] le (isP i) one := by
    ipra_cases isP_01 i as [off,on]
    · exact le_congr off.eqSymm (.eqRefl _) (zero_le _)
    · exact le_congr on.eqSymm (.eqRefl _) (le_refl _)
  have e := le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right (inst2 exponent i c) mask)
  refine le_trans (pw_le_pw _ (le_of_lt (lt_pw (le_refl two) i))) ?_
  exact le_congr (pw_pow _ _ _).eqSymm (.eqRefl _)
    (pw_le_pw_exp Common.one_le_two (mul_le_mul_left i e))

theorem small (N c : PTm n) : Γ ⊢[PRAAx] le (product N c) (pw two (two*c)) := by
  have h : Γ ⊢[PRAAx] le (product N c)
      (ap2 (prodF one) N zero*pw two (ap2 (sumF bits) N c)) := by
    refine prod_le_prod_pw _ _ _ _ _ _ _ _ ?_
    ipra_enter [_hi] using [pw]
    simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
    exact le_congr (.eqRefl _) (one_mul _).eqSymm (term _ _)
  have e := (congrMul (Γ := Γ) (prod_one N zero) (.eqRefl (pw two (ap2 (sumF bits) N c)))).eqTrans
    (one_mul _)
  exact le_trans (le_congr (.eqRefl _) e h)
    (pw_le_pw_exp Common.one_le_two (le_trans (le_add_right _ _) (sum_bits N c)))

def allowance (N H c r : PTm n) := pw H c * product N r

ipra_subst allowance [subst_product]

theorem allowance_pos (N c r : PTm n) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le one (allowance N H c r) :=
  Common.one_le_mul _ _ (pw_one_le hh c) (positive N r)

theorem allowance_value (c r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt p N) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] val p (allowance N H c r) ≐ c*val p H + quo r (pw two p) :=
  (val_mul hp (Common.pos_of_one_le (pw_one_le hh c)) (Common.pos_of_one_le (positive N r))).eqTrans
    (congrAdd (val_power p H c hp hh) (valuation r hp hi))

theorem allowance_small (N c r : PTm n) (smallH : Γ ⊢[PRAAx] le H (pw two X)) :
    Γ ⊢[PRAAx] le (allowance N H c r) (pw two (X*c+two*r)) := by
  have left := le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw c smallH)
  exact le_congr (.eqRefl _) (pw_add _ _ _).eqSymm (Common.mul_le_mul left (small N r))

#print axioms valuation
#print axioms sum_bits
#print axioms small
#print axioms allowance_value
#print axioms allowance_small

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerDyadic
