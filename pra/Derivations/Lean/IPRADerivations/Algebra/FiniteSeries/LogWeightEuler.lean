import IPRADerivations.Algebra.FiniteSeries.LogWeightSums
import IPRADerivations.Algebra.FiniteSeries.JetEulerPower
import IPRADerivations.Algebra.FiniteSeries.JetEulerRectangle
import IPRADerivations.Algebra.FiniteSeries.FactorActions
import IPRADerivations.Algebra.FiniteSeries.PowerComposition

/-! # Differentiate the outer logarithmic integral

For each pair (r,s), differentiation lowers the power of Y by
one, giving precisely the sum of the two exponents in the inner
integral and the differential. Their product is a rectangular sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_outer_term_euler (p h F R S N U Y χ ω r s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F)) :
    let E := jetEuler (pw p h) F N
    let mul := jetMul (pw p h) F R S N
    Γ ⊢[PRAAx] E (logOuterTerm p h F R S N U Y χ ω r s) ≐
      mul (mul (logInnerTerm p h F R S N U Y χ r)
        (logDifferentialTerm p h F R S N U Y ω s)) (E Y) := by
  let q := pw p h
  let I := pred (pw p two)
  let a := entry χ (pred p + r*I)
  let b := entry ω (s*I)
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have e := succ_add (Γ := Γ) p ((r+s)*I)
  have c : Γ ⊢[PRAAx] coeffScale q F (succ (p + (r+s)*I)) (logOuter p h F R S U r s a b) ≐
      coeffMul q F R S (logInner p h F R S U r a) (logDifferential p h F R S U s b) := by
    refine Prf.eqTrans ?_ (log_outer_row _ _ _ _ _ _ _ _ _ _ hp h3 hh hF)
    ipra_rw [e] using [subst_coeffScale]
  have add : Γ ⊢[PRAAx] p + (r+s)*I ≐ (p+r*I) + s*I := by ipra_ring
  refine (jet_euler_congr _ _ _ (jet_act_congr _ _ _ _ _ (.eqRefl _)
    (jet_power_congr _ _ _ _ _ (.eqRefl _) e))).eqTrans ?_
  refine (jet_euler_monomial _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine (jet_act_congr _ _ _ _ _ c (jet_power_congr _ _ _ _ _ (.eqRefl _) add)).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_power_add _ _ _ _ _ _ _ _ hq hF hR)).eqTrans
    (jet_factor_action _ _ _ _ _ _ _ _ _ hq hF hR)

theorem log_outer_euler (p h F R S N d U Y χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F)) :
    let E := jetEuler (pw p h) F N
    let mul := jetMul (pw p h) F R S N
    let A := logInnerSum p h F R S N d U Y χ
    let W := logDifferentialSum p h F R S N d U Y ω
    Γ ⊢[PRAAx] E (logOuterSum p h F R S N d U Y χ ω) ≐ mul (mul A W) (E Y) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) h
  refine jet_euler_rectangle logInnerBody logDifferentialBody logOuterBody
    _ _ _ _ _ _ _ _ _ _ _ pos ?_
  ipra_enter [_hi] with [hp,h3,hh,hF,hR] using [subst_prime,pw,subst_jetEuler,
    subst_jetMul,subst_logSumData,subst_logOuterData,subst_inst2]
  refine (jet_euler_congr _ _ _ (log_outer_at _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (log_outer_term_euler _ _ _ _ _ _ _ _ _ _ _ _ hp h3 hh hF hR).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _
    (jet_mul_congr _ _ _ _ _ (log_inner_at _ _ _ _ _ _ _ _ _ _).eqSymm
      (log_differential_at _ _ _ _ _ _ _ _ _ _).eqSymm) (.eqRefl _)

#print axioms log_outer_term_euler
#print axioms log_outer_euler

end LeanProofs.IPRA.Algebra.FiniteSeries
