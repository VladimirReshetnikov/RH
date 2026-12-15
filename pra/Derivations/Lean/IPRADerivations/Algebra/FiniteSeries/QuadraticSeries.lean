import IPRADerivations.Algebra.FiniteSeries.ExponentialOrder
import IPRADerivations.Algebra.FiniteSeries.MonomialRescale
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.SumConstant

/-! # Quadratic exponential on a truncated series

Use the monomial h z² and keep orders through the integer part of
d/2. The constant coefficient is one, and a change of scale by z
acts on h by multiplication by z². -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticSeries (p k F R S d h : PTm n) :=
  let q := pw p k
  orderExp p k F R S (coeffUnit q F R S) (succ d)
    (jetMonomial q F (succ d) two h) (quo d two)
omit [Coefficients] in
ipra_subst quadraticSeries [pw,subst_orderExp,subst_coeffUnit,subst_jetMonomial,quo]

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

theorem quadratic_rescale (p k F R S d z h : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let Q := quadraticSeries p k F R S d
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) z (Q h) ≐
      Q (coeffMul q F R S (coeffPower q F R S z two) h) := by
  refine (rescale_order_exp _ _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact order_exp_congr _ _ _ _ _ _ _ _ (jet_rescale_monomial _ _ _ _ _ _ _ _)

#print axioms subst_quadraticSeries
#print axioms quadratic_series_initial
#print axioms quadratic_rescale

end LeanProofs.IPRA.Algebra.FiniteSeries
