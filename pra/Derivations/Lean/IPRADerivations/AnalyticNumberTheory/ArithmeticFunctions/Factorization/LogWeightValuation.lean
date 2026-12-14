import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LogWeightBounds
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-! # Valuations of the individual logarithmic denominators -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.LogWeight

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open Primes (prime)
open Valuation (val)
open ValuationMul (p_pos val_congr val_zero_of_not_dvd val_mul not_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gcd_power_dvd_of_val (p h x b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] le one x) (bound : Γ ⊢[PRAAx] le (val p x) b) :
    Γ ⊢[PRAAx] dvd (gcd x (pw p h)) (pw p b) := by
  have pos := Common.pos_of_one_le hx
  have h2 := hp.andE₁
  have hm := Valuation.cof_eq_succ_pred h2 pos
  have cop := gcd_prime hp (Valuation.cof_not_dvd h2 pos)
  have high := gcd_comm_one (Valuation.pw_pos' (p_pos h2) h)
    (Totient.coprime_pow hm (gcd_comm_one hm cop) h)
  have hg := gcd_pos (B := pw p h) pos
  have hd := gcd_dvd' (b := pw p h) pos
  refine dvd_trans' hg (Valuation.pw_val_pos h2) ?_ (WeightedMangoldt.pw_dvd_pw h2 bound)
  refine gauss hg (coprime_dvd_left hg hd.andE₂ high) ?_
  exact dvd_congr ((Valuation.cof_eq h2).eqTrans (mul_comm _ _)) hd.andE₁

theorem val_le_of_small (p x a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] le one x) (small : Γ ⊢[PRAAx] lt x (pw p (succ a))) :
    Γ ⊢[PRAAx] le (val p x) a := by
  ipra_cases (lt_or_le a (val p x)) as [large,ok] with [hp,hx,small]
  · have w := pw_le_pw_exp (le_trans Common.one_le_two hp) large
    exact le_lt_absurd _ (le_trans w
      (dvd_le' (Valuation.pw_val_pos hp) Valuation.val_dvd (Common.pos_of_one_le hx))) small
  · exact ok

theorem period_succ (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] succ (pred (pw p two)) ≐ p*p :=
  (Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp) two)).eqSymm.eqTrans
    (Common.pw_two p)

theorem outer_split (p l : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] succ p + l * pred (pw p two) ≐ (one + l * pred p) * succ p := by
  have a := natEq (period_succ p hp)
  have b := natEq (p_pos hp)
  ipra_lc Groth.ι (Q.mk Γ l) * (a + Groth.ι (Q.mk Γ (succ p)) * b)

theorem outer_val (p l : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p (succ p + l * pred (pw p two)) ≐ val p (one + l * pred p) := by
  have h2 := hp.andE₁
  have hs := Common.pos_of_one_le (Common.one_le_succ (Γ := Γ) p)
  have unit : Γ ⊢[PRAAx] neg (dvd p (succ p)) :=
    .impI ((not_dvd_one h2.wk).impE (dvd_sub' (p_pos h2.wk)
      (dvd_congr (by ipra_ring) Prf.hyp0) (dvd_self' (p_pos h2.wk))))
  refine (val_congr _ (outer_split _ _ h2)).eqTrans ?_
  refine (val_mul hp (Common.pos_of_one_le (le_add_right _ _)) hs).eqTrans ?_
  exact (congrAdd (.eqRefl _) (val_zero_of_not_dvd h2 hs unit)).eqTrans (add_zero _)

private theorem inner_one_unit (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] neg (dvd p (p + one * pred (pw p two))) := by
  have e : Γ ⊢[PRAAx] one + (p + one * pred (pw p two)) ≐ p * succ p :=
    (show Γ ⊢[PRAAx] one + (p + one * pred (pw p two)) ≐
        p + succ (pred (pw p two)) by ipra_ring).eqTrans
      ((congrAdd (.eqRefl _) (period_succ p hp)).eqTrans (by ipra_ring))
  exact .impI ((not_dvd_one hp.wk).impE (dvd_sub' (p_pos hp.wk)
    (dvd_of_eq' (p_pos hp.wk) e.wk) Prf.hyp0))

theorem inner_val_le (p r l : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hr : Γ ⊢[PRAAx] le r l) (hl : Γ ⊢[PRAAx] le one l) :
    Γ ⊢[PRAAx] le (val p (p + r * pred (pw p two))) l := by
  have hp := le_of_lt h3
  have hk := le_trans (le_trans Common.one_le_two hp) (le_add_right p (r * pred (pw p two)))
  ipra_cases (lt_or_eq_of_le hl) as [high,low] with [h3,hp,hk,hr,hl]
  · exact val_le_of_small p _ l hp hk (inner_lt_power p r l h3 hr high)
  ipra_cases (zero_or_succ r) as [z,pos] with [hp,hk,hr,hl,low]
  · refine le_congr ((val_congr p ?_).eqTrans (WeightedMangoldt.val_pw one hp)).eqSymm
      (.eqRefl _) hl
    ipra_rw [z,Common.pw_one] using [pw]
    ipra_ring
  · have e := le_antisymm (le_congr (.eqRefl _) low.eqSymm hr) (Common.one_le_of_pos pos)
    refine Common.le_of_eq_zero (val_zero_of_not_dvd hp (Common.pos_of_one_le hk) ?_)
    ipra_rw [e] using [dvd,rem,pw]
    exact inner_one_unit _ hp

#print axioms gcd_power_dvd_of_val
#print axioms val_le_of_small
#print axioms period_succ
#print axioms outer_split
#print axioms outer_val
#print axioms inner_val_le

end LeanProofs.IPRA.AnalyticNumberTheory.LogWeight
