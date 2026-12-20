import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LogWeightScalars
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction

/-! # The two initial ramified scalar weights

At r = 1 the inner denominator is p, with cofactor one. The
outer denominators for s = 0 and s = 1 are p + 1 and 2p.
Their inverse cofactors give one and one half after projection.
The doubled second weight already equals one modulo pʰ. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.LogWeight

open_ipra
open Primes (prime)
open Valuation (val)
open ValuationMul (p_pos val_congr val_zero_of_not_dvd not_dvd_one)
open ModularArithmetic (prime_power_inverse prime_power_inverse_lt base_divides_power)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_sub' dvd_le' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_val_p (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p p ≐ one :=
  (val_congr p (Common.pw_one p).eqSymm).eqTrans (WeightedMangoldt.val_pw one hp.andE₁)

theorem ramified_val_next (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p (p+one) ≐ zero := by
  have h2 := hp.andE₁
  have pos := le_trans (le_trans Common.one_le_two h2) (le_add_right p one)
  refine val_zero_of_not_dvd h2 (Common.pos_of_one_le pos) (.impI ?_)
  exact (not_dvd_one h2.wk).impE (dvd_sub' (p_pos h2.wk)
    (dvd_congr (add_comm p one) Prf.hyp0) (dvd_self' (p_pos h2.wk)))

theorem ramified_val_double (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) : Γ ⊢[PRAAx] val p (two*p) ≐ one := by
  have ht := Common.pos_of_one_le (Γ := Γ) Common.one_le_two
  have unit : Γ ⊢[PRAAx] neg (dvd p two) :=
    .impI (le_lt_absurd _ (dvd_le' (p_pos hp.andE₁.wk) Prf.hyp0 ht.wk) h3.wk)
  refine (ValuationMul.val_mul hp ht (p_pos hp.andE₁)).eqTrans ?_
  exact (congrAdd (val_zero_of_not_dvd hp.andE₁ ht unit) (ramified_val_p p hp)).eqTrans (zero_add _)

private theorem factor_inverse (p h x a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] le one h) (hx : Γ ⊢[PRAAx] le one x)
    (fac : Γ ⊢[PRAAx] x ≐ pw p (val p x) * a) :
    Γ ⊢[PRAAx] rem (cofactorInverse p h x * a) (pw p h) ≐ one := by
  have h2 := hp.andE₁
  have eq := Common.mul_cancel_eq (Valuation.pw_val_pos h2)
    (fac.eqSymm.eqTrans (Valuation.cof_eq h2))
  exact (congrAp2 remF (congrMul (.eqRefl _) eq) (.eqRefl _)).eqTrans
    (prime_power_inverse p h _ hp hh (Valuation.cof_not_dvd h2 (Common.pos_of_one_le hx)))

private theorem project_one (p h a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] le one h) (eq : Γ ⊢[PRAAx] rem a (pw p h) ≐ one) :
    Γ ⊢[PRAAx] rem a p ≐ one := by
  have h2 := hp.andE₁
  have hq := pw_one_le (le_trans Common.one_le_two h2) h
  have red := Division.rem_rem_of_mul (x := a) (p_pos h2) (Common.pos_of_one_le hq)
    (eq_of_dvd' (p_pos h2) (base_divides_power _ _ h2 hh))
  exact red.eqSymm.eqTrans ((congrAp2 remF eq (.eqRefl _)).eqTrans (Euler.rem_small h2 h2))

theorem ramified_inverse_p (p h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] cofactorInverse p h p ≐ one := by
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  refine (Euler.rem_small hq (prime_power_inverse_lt p h _ hp hh)).eqSymm.eqTrans ?_
  refine (congrAp2 remF (Common.mul_one_right _).eqSymm (.eqRefl _)).eqTrans ?_
  refine factor_inverse p h p one hp hh (le_trans Common.one_le_two hp.andE₁) ?_
  ipra_rw [ramified_val_p p hp,Common.pw_one,Common.mul_one_right] using [pw]

theorem inner_weight_zero (p h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] innerWeight p h zero ≐ one := by
  dsimp only [innerWeight]
  ipra_rw [zero_mul,add_zero,ramified_inverse_p p h hp hh,ramified_val_p p hp,
    monus_self,pw_zero,one_mul] using [subst_cofactorInverse,pw,val]

theorem ramified_inverse_next (p h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] rem (cofactorInverse p h (p+one) * cofactorInverse p h p) p ≐ one := by
  let c := cofactorInverse p h (p+one)
  have hx := le_trans (le_trans Common.one_le_two hp.andE₁) (le_add_right p one)
  have fac : Γ ⊢[PRAAx] p+one ≐ pw p (val p (p+one)) * (p+one) := by
    ipra_rw [ramified_val_next p hp,pw_zero,one_mul] using [pw]
  have proj := project_one p h _ hp hh (factor_inverse p h (p+one) _ hp hh hx fac)
  refine (congrAp2 remF ((congrMul (.eqRefl _) (ramified_inverse_p p h hp hh)).eqTrans
    (Common.mul_one_right _)) (.eqRefl _)).eqTrans ?_
  refine (Division.div_mod_add_mul (k := c) (p_pos hp.andE₁)).andE₂.eqSymm.eqTrans ?_
  exact (congrAp2 remF (by unfold c; ipra_ring) (.eqRefl _)).eqTrans proj

theorem ramified_inverse_double (p h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] rem (two * (cofactorInverse p h (two*p) * cofactorInverse p h p)) (pw p h) ≐ one := by
  have hx := Common.one_le_mul two p Common.one_le_two (le_trans Common.one_le_two hp.andE₁)
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans (factor_inverse _ _ _ two hp hh hx ?_)
  · ipra_rw [ramified_inverse_p p h hp hh,Common.mul_one_right,mul_comm]
  · ipra_rw [ramified_val_double p hp h3,Common.pw_one,mul_comm] using [pw]

theorem ramified_inverse_double_mod (p h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] rem (two * (cofactorInverse p h (two*p) * cofactorInverse p h p)) p ≐ one :=
  project_one _ _ _ hp hh (ramified_inverse_double p h hp h3 hh)

#print axioms ramified_val_p
#print axioms ramified_val_next
#print axioms ramified_val_double
#print axioms ramified_inverse_p
#print axioms inner_weight_zero
#print axioms ramified_inverse_next
#print axioms ramified_inverse_double
#print axioms ramified_inverse_double_mod

end LeanProofs.IPRA.AnalyticNumberTheory.LogWeight
