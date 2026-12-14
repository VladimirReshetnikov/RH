import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic
import IPRADerivations.Algebra.FiniteSeries.MonomialScaleMap

/-! # Transport of the quadratic exponential

Apply the coefficient map to the finite sum. The multiplier
in each term is a natural number, including at degrees where
the factorial is a zero divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

theorem jet_map_quadratic (φ : PTm 2) (p k D R S J r s x d h : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x) :
    Γ ⊢[PRAAx] jetMap φ (succ d) x (quadraticSeries p k D R S d h) ≐
      quadraticSeries p k J r s d (inst2 φ h x) := by
  refine jet_map_sum φ orderExpBody orderExpBody _ _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [_hi] with [hq,hD,hR,hJ,hr,hom] using
    [subst_jetMainData,subst_coeffUnit,subst_jetMonomial,subst_inst2,subst_coeffHom,pw]
  ipra_rw [order_exp_at,order_exp_at] using [subst_jetMap]
  exact jet_map_scaled_monomial_power φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hJ hr hom

#print axioms jet_map_quadratic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
