import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PeriodicPowers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderPower
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.SingleResidueSum

/-! # Reading Ramanujan coefficients at a large integer

The two natural folds lie strictly below B^P − 1. Reducing them
modulo B distinguishes them by their constant coefficient φ(P). -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PowerTest

open_ipra exports
open LeanProofs.IPRA.Foundations.NaturalGram
open LeanProofs.IPRA.Foundations.SingleIndexSums (rem_sum_supported_at)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B P : PTm n}

def budget (f : PTm 2) (P : PTm n) := P * ap2 (sumF f) P P
def threshold (P : PTm n) := succ two + phi P + budget samples.pos P + budget samples.neg P
ipra_subst budget [subst_ap2]
ipra_subst threshold [subst_budget,phi]

theorem large (hb : Γ ⊢[PRAAx] le (threshold P) B) : Γ ⊢[PRAAx] le (succ two) B := by
  unfold threshold at hb
  ipra_le! with [hb]

theorem modulus_large (hb : Γ ⊢[PRAAx] le (succ two) B) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le two (monus (pw B P) one) := by
  have hi := le_trans hb (le_base_pw hp)
  have eq := OrderPower.pw_eq_succ (le_of_lt hb) (Common.pos_of_one_le hp)
  exact Order.le_of_lt_succ (le_congr (.eqRefl _) eq hi)

theorem small_value (f : PTm 2) (hp : Γ ⊢[PRAAx] le one P)
    (fit : Γ ⊢[PRAAx] le (two + budget f P) B) :
    Γ ⊢[PRAAx] lt (value f B P) (monus (pw B P) one) := by
  have hb : Γ ⊢[PRAAx] le two B := le_trans (le_add_right _ _) fit
  have pos := le_trans Common.one_le_two hb
  have cap : Γ ⊢[PRAAx] le (value f B P) (budget f P * pw B (pred P)) := by
    unfold budget
    refine le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm (sum_le_uniform_bound _ ?_)
    ipra_enter [hi] with [pos]
    refine le_congr (terms_at _ _ _ _ _).eqSymm (.eqRefl _) ?_
    rw [powers_at]
    exact Common.mul_le_mul (sum_term_le _ hi) (pw_le_pw_exp pos (Common.le_pred_of_lt hi))
  have hi := mul_le_mul_right (pw B (pred P)) fit
  have lo := pw_one_le pos (pred P)
  have eq := (OrderPower.pw_eq_succ hb (Common.pos_of_one_le hp)).eqSymm.eqTrans
    ((congrAp2 powF (Common.pos_of_one_le hp) (.eqRefl B)).eqTrans (pw_succ _ _))
  ipra_le! with [hi,lo,eq,cap]

private theorem constant (f : PTm 2) (hp : Γ ⊢[PRAAx] le one P)
    (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] rem (value f B P) B ≐ rem (inst2 f zero P) B := by
  have hz : Γ ⊢[PRAAx] inst2 (terms f powers) zero (pairT P B) ≐ inst2 f zero P := by
    refine (terms_at _ _ _ _ _).eqTrans ?_
    rw [powers_at]
    exact (congrMul (.eqRefl _) (pw_zero _)).eqTrans (Common.mul_one_right _)
  refine (rem_sum_supported_at _ (Common.pos_of_one_le hb) hp ?_).eqTrans (rem_of_eq hz)
  ipra_enter [_hi,ne]
  refine dvd_congr (terms_at _ _ _ _ _).eqSymm (dvd_congr (mul_comm _ _) ?_)
  rw [powers_at]
  exact dvd_mul_all _ (Common.dvd_pw _ (OrderTactics.one_le_of_ne_zero (Order.ne_symm ne)))

theorem different (hp : Γ ⊢[PRAAx] le one P) (hb : Γ ⊢[PRAAx] le (threshold P) B) :
    Γ ⊢[PRAAx] neg (value samples.pos B P ≐ value samples.neg B P) := by
  have pos := le_trans Common.one_le_two (le_of_lt (large hb))
  have small : Γ ⊢[PRAAx] lt (phi P) B := by
    unfold threshold at hb
    ipra_le! with [hb]
  have hz : Γ ⊢[PRAAx] inst2 samples.pos zero P ≐ phi P + inst2 samples.neg zero P := by
    have h := signed_zero hp
    rw [← samples_at] at h
    exact (add_zero _).eqSymm.eqTrans h
  ipra_enter [eq] with [hp,pos,small,hz]
  have hit := (constant samples.pos hp pos).eqSymm.eqTrans
    ((rem_of_eq eq).eqTrans (constant samples.neg hp pos))
  refine (Common.not_dvd_of_lt (Order.phi_positive hp) small).impE ?_
  exact (rem_of_balanced_add (Common.pos_of_one_le pos) hz.eqSymm
    (zero_add _) (.eqRefl _) hit).eqTrans (rem_zero _)

#print axioms subst_budget
#print axioms subst_threshold
#print axioms large
#print axioms modulus_large
#print axioms small_value
#print axioms different

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PowerTest
