import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnivariateCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveConstant
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder

/-! # Constant coefficient of the univariate split curve

Positive exponential orders contain positive powers of the
quadratic monomial. Hence only the initial term survives. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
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
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_series_initial (p k F R S d h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] entry (quadraticSeries p k F R S d h) zero ≐ coeffUnit (pw p k) F R S := by
  have hN : Γ ⊢[PRAAx] lt zero (succ d) := Common.one_le_succ d
  have low := jet_monomial_vanish (Γ := Γ) (pw p k) F (succ d) two h
  refine jet_sum_constant _ _ _ _ _ _ _ _ hq hF hR hN ?_ ?_
  · refine (entry_congr (order_exp_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (entry_congr (jet_main_initial _ _ _ _ _ _ _ _ hp hq hF hR) (.eqRefl _)).eqTrans ?_
    exact (sequence_decode constantBody hN).eqTrans (constant_zero _ _ _)
  · ipra_enter [hi,_hm] with [hN,low] using [subst_jetMainData,subst_jetVanish,subst_jetMonomial,pw,quo]
    refine (entry_congr (order_exp_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact jet_main_below _ _ _ _ _ _ _ _ _ _ _ _ low hN (Common.one_le_mul _ _ Common.one_le_two hi)

theorem split_series_initial (p k F R S d a h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] entry (splitSeries p k F R S d a h) zero ≐ coeffUnit (pw p k) F R S := by
  have hN : Γ ⊢[PRAAx] lt zero (succ d) := Common.one_le_succ d
  refine jet_mul_unit_at_zero _ _ _ _ _ _ _ hq hF hR hN ?_
    (quadratic_series_initial _ _ _ _ _ _ _ hp hq hF hR)
  exact (sequence_decode readT hN).eqTrans
    (readT_row (cleared_curve_initial _ _ _ _ _ _ _ _ hp hq hF hR))

#print axioms quadratic_series_initial
#print axioms split_series_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
