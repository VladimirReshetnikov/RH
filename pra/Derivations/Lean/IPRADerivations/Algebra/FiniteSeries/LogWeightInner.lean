import IPRADerivations.Algebra.FiniteSeries.LogWeightSums
import IPRADerivations.Algebra.FiniteSeries.JetEulerPower

/-! # Differentiate the inner logarithmic integral

The r-th coefficient contributes p^(r+1) U^r χ_r. Keeping the
common derivative of the argument outside the sum permits a
subsequent change of variable in the coefficient polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients
open private readLogSum from IPRADerivations.Algebra.FiniteSeries.LogWeightSums

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def logInnerSlopeTerm (p h F R S N U Y χ r : PTm n) :=
  let q := pw p h
  let e := pred p + r * pred (pw p two)
  jetAct q F R S N (coeffScale q F (pw p (succ r))
    (coeffMul q F R S (coeffPower q F R S U r) (entry χ e))) (jetPower q F R S N Y e)
omit [Coefficients] in
ipra_subst logInnerSlopeTerm [pw,subst_jetAct,subst_jetPower,subst_entry]

def logInnerSlopeBody : PTm 2 := readLogSum logInnerSlopeTerm

theorem log_inner_slope_at (p h F R S N U Y χ r : PTm n) :
    Γ ⊢[PRAAx] inst2 logInnerSlopeBody r (logSumData p h F R S N U Y χ) ≐
      logInnerSlopeTerm p h F R S N U Y χ r := by
  ipra_eval [logInnerSlopeBody,readLogSum,logSumData,tripleData,subst_logInnerSlopeTerm]

def logInnerSlope (p h F R S N d U Y χ : PTm n) :=
  jetSum logInnerSlopeBody (pw p h) F N (succ d) (logSumData p h F R S N U Y χ)
omit [Coefficients] in
ipra_subst logInnerSlope [pw,subst_jetSum,subst_logSumData]

variable [ModularCoefficients]

theorem log_inner_term_euler (p h F R S N U Y χ r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F)) :
    let E := jetEuler (pw p h) F N
    let mul := jetMul (pw p h) F R S N
    Γ ⊢[PRAAx] E (logInnerTerm p h F R S N U Y χ r) ≐
      mul (logInnerSlopeTerm p h F R S N U Y χ r) (E Y) := by
  let q := pw p h
  let e := pred p + r * pred (pw p two)
  let a := entry χ e
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  have deg := (congrAdd pos (.eqRefl (r * pred (pw p two)))).eqTrans (succ_add _ _)
  have c : Γ ⊢[PRAAx] coeffScale q F (succ e) (logInner p h F R S U r a) ≐
      coeffScale q F (pw p (succ r)) (coeffMul q F R S (coeffPower q F R S U r) a) := by
    refine Prf.eqTrans ?_ (log_inner_row _ _ _ _ _ _ _ _ hp h3 hh)
    ipra_rw [deg] using [subst_coeffScale]
  refine (jet_euler_congr _ _ _ (jet_act_congr _ _ _ _ _ (.eqRefl _)
    (jet_power_congr _ _ _ _ _ (.eqRefl _) deg))).eqTrans ?_
  refine (jet_euler_monomial _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (jet_act_congr _ _ _ _ _ c (.eqRefl _)) (.eqRefl _)

theorem log_inner_euler (p h F R S N d U Y χ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F)) :
    let E := jetEuler (pw p h) F N
    let mul := jetMul (pw p h) F R S N
    Γ ⊢[PRAAx] E (logInnerSum p h F R S N d U Y χ) ≐
      mul (logInnerSlope p h F R S N d U Y χ) (E Y) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) h
  refine jet_euler_sum_mul logInnerBody logInnerSlopeBody _ _ _ _ _ _ _ _ _ pos ?_
  ipra_enter [_hi] with [hp,h3,hh,hF,hR] using [subst_prime,pw,subst_jetEuler,
    subst_jetMul,subst_logSumData,subst_inst2]
  refine (jet_euler_congr _ _ _ (log_inner_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (log_inner_term_euler _ _ _ _ _ _ _ _ _ _ hp h3 hh hF hR).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (log_inner_slope_at _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)

#print axioms log_inner_slope_at
#print axioms log_inner_term_euler
#print axioms log_inner_euler

end LeanProofs.IPRA.Algebra.FiniteSeries
