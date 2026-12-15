import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaOrderProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinWeight
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.MonomialRescale
import IPRADerivations.Algebra.FiniteSeries.ScalarMap

/-! # Addition in the parameter of the quadratic exponential

The order cutoff is the quotient of the requested degree by two.
Taking a variable power only multiplies the parameter by the
exponent. Use a normalized parameter in the successor step. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_add (p k F R S d h v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let Q := quadraticSeries p k F R S d
    Γ ⊢[PRAAx] Q (coeffAdd q F h v) ≐ jetMul q F R S (succ d) (Q h) (Q v) := by
  intro q Q
  have cut : Γ ⊢[PRAAx] le (succ d) (two * succ (quo d two)) :=
    Division.lt_mul_succ_quo (.eqRefl two)
  refine (order_exp_congr _ _ _ _ _ _ _ _ (jet_add_monomial _ _ _ _ _ _).eqSymm).eqTrans ?_
  exact order_exp_product _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (jet_monomial_vanish _ _ _ _ _) (jet_monomial_vanish _ _ _ _ _) cut

theorem quadratic_power (p k F R S d h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (norm : Γ ⊢[PRAAx] coeffScale (pw p k) F one h ≐ h) :
    let q := pw p k
    let Q := quadraticSeries p k F R S d
    Γ ⊢[PRAAx] Q (coeffScale q F j h) ≐ jetPower q F R S (succ d) (Q h) j := by
  dsimp only
  ipra_induct j using [subst_quadraticSeries,subst_coeffScale,subst_jetPower,pw]
  · have nil := ModularCoefficients.coeff_scale_dvd (pw p k) F zero h
      (le_trans Common.one_le_two hq) (rem_zero _)
    ipra_rw [nil,jet_power_zero] using [subst_quadraticSeries]
    refine (order_exp_congr _ _ _ _ _ _ _ _ (jet_monomial_zero _ _ _ _)).eqTrans ?_
    exact order_exp_zero _ _ _ _ _ _ _ _ hp hq hF hR
  · ipra_step [ih] with [hp,hq,hF,hR,norm] using [subst_prime,pw,subst_quadraticSeries,
      subst_coeffScale,subst_jetPower]
    ipra_rw [coeff_scale_succ _ _ _ _ (le_trans Common.one_le_two hq),norm,
      quadratic_add _ _ _ _ _ _ _ _ hp hq hF hR,ih,jet_power_succ]
      using [subst_quadraticSeries,subst_coeffAdd,subst_jetMul]

#print axioms quadratic_add
#print axioms quadratic_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
