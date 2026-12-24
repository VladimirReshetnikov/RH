import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerExponent

/-! # Teichmüller weights for a divisor of the prime-field period

If q−1 = hM then the h-th power W of a lifted unit has period M.
At any exponent v, a residue represented by g^b has lifted weight W^(vb).
At zero the lifted weight vanishes for a positive exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_pow_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k g h M i b t e : PTm n}

def root (q k g h : PTm n) := pw (teichmullerPower q k g) h
ipra_subst root [pw,subst_teichmullerPower]

theorem root_period (hq : Γ ⊢[PRAAx] prime q) (hk : Γ ⊢[PRAAx] le one k)
    (hg : Γ ⊢[PRAAx] neg (dvd q g)) (level : Γ ⊢[PRAAx] pred q ≐ h*M) :
    Γ ⊢[PRAAx] rem (pw (root q k g h) M) (pw q k) ≐ one := by
  have bound := le_trans hq.andE₁ (le_base_pw hk)
  refine (rem_of_eq ((pw_pow _ h M).eqTrans (congrAp2 powF level.eqSymm (.eqRefl _)))).eqTrans ?_
  exact (teichmuller_unit q k g hq hk hg).eqTrans (Euler.rem_small bound bound)

theorem root_residue (k g h : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] rem (root q k g h) q ≐ rem (pw g h) q :=
  rem_pow_congr (prime_eq_succ_pred hq) (teichmuller_residue q k g hq) h

/-- Each complementary pair of powers reads as one at the chosen residue. -/
theorem root_term (k : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hg : Γ ⊢[PRAAx] neg (dvd q g)) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hi : Γ ⊢[PRAAx] le i M) :
    Γ ⊢[PRAAx] rem (pw (root q k g h) (monus M i) * pw (pw g h) i) q ≐ one := by
  have r := rem_pow_congr (prime_eq_succ_pred hq) (root_residue k g h hq) (monus M i)
  refine (Division.rem_mul_congr_all r (.eqRefl (rem (pw (pw g h) i) q))).eqTrans ?_
  have split := (add_comm (monus M i) i).eqTrans (eq_add_of_le hi).eqSymm
  refine (rem_of_eq ((pw_add _ _ _).eqSymm.eqTrans (congrAp2 powF split (.eqRefl _)))).eqTrans ?_
  refine (rem_of_eq ((pw_pow _ _ _).eqTrans (congrAp2 powF level.eqSymm (.eqRefl _)))).eqTrans ?_
  exact (RSA.fermat_unit_at hq hg).eqTrans (Euler.rem_small hq.andE₁ hq.andE₁)

theorem root_period_mod_prime (k : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hg : Γ ⊢[PRAAx] neg (dvd q g)) (level : Γ ⊢[PRAAx] pred q ≐ h*M) :
    Γ ⊢[PRAAx] rem (pw (root q k g h) M) q ≐ one := by
  have hit := root_term k hq hg level (zero_le M)
  ipra_rw [monus_zero,pw_zero,Common.mul_one_right] at hit using [rem,pw]
  exact hit

theorem root_unit (k : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hg : Γ ⊢[PRAAx] neg (dvd q g)) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] neg (dvd q (M * pw (root q k g h) M)) := by
  have d := dvd_of_multiple (level.eqTrans (mul_comm h M))
  have small := lt_of_le_of_lt (dvd_le_of_pos d (Common.pos_of_one_le (Common.one_le_pred hq.andE₁)))
    (Common.pred_lt (prime_eq_succ_pred hq))
  have r := (root_period_mod_prime k hq hg level).eqTrans (Euler.rem_small hq.andE₁ hq.andE₁).eqSymm
  have eq := (Division.rem_mul_congr_all (.eqRefl (rem M q)) r).eqTrans
    ((rem_of_eq (Common.mul_one_right M)).eqTrans (Euler.rem_small hq.andE₁ small))
  exact .impI ((Common.ne_of_lt (a := zero) hm).wk.impE (Prf.hyp0.eqSymm.eqTrans eq.wk))

theorem root_power (h v : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hk : Γ ⊢[PRAAx] le one k) (hit : Γ ⊢[PRAAx] rem (pw g b) q ≐ rem t q) :
    Γ ⊢[PRAAx] rem (pw (root q k g h) (v*b)) (pw q k) ≐
      rem (pw t (liftExponent q k (h*v))) (pw q k) := by
  refine Prf.eqTrans (rem_of_eq ?_) (lift_congr (h*v) hq hk hit)
  unfold root teichmullerPower liftExponent
  refine (pw_pow _ _ _).eqTrans ((pw_pow _ _ _).eqTrans ?_)
  refine Prf.eqTrans (congrAp2 powF ?_ (.eqRefl g)) (pw_pow _ _ _).eqSymm
  ipra_ring

theorem lift_zero (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le one k)
    (he : Γ ⊢[PRAAx] le one e) (off : Γ ⊢[PRAAx] dvd q t) :
    Γ ⊢[PRAAx] rem (pw t (liftExponent q k e)) (pw q k) ≐ zero := by
  have hit : Γ ⊢[PRAAx] rem t q ≐ rem zero q := off.eqTrans (rem_zero q).eqSymm
  refine (lift_congr e hq hk hit).eqTrans ?_
  exact (rem_of_eq (Common.pw_zero_base (Common.pos_of_one_le (lift_positive k hq he)))).eqTrans
    (rem_zero _)

#print axioms subst_root
#print axioms root_period
#print axioms root_residue
#print axioms root_term
#print axioms root_period_mod_prime
#print axioms root_unit
#print axioms root_power
#print axioms lift_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights
