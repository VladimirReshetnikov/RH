import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTwistSource
import IPRADerivations.Algebra.FiniteSeries.UnitSeries

/-! # Normalization of the two series in the cyclic comparison

Both the original curve and the prescribed exponential are supported
series with constant term one. The same holds for the inverse by
applying the exponential result to the negative argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1920000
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

theorem curve_unit_series (p k F R S X d L a h B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (ord : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (FiniteSeries.wordBlock d L)) :
    Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L (curveAtForm p k F R S X d L a h B) := by
  have mask := jet_support_act _ _ _ _ R S _ X _ form
  have van := jet_vanish_act _ _ R S _ X _ _ ord
  exact .andI (split_curve_support _ _ _ _ _ _ _ _ _ _ mask)
    (.andI (split_curve_unit _ _ _ _ _ _ _ _ _ _ hp hq hF hR mask van)
      (split_curve_constant _ _ _ _ _ _ _ _ _ _ hp hq hF hR mask van))

theorem exponential_unit_series (p k F R S X d L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two)) :
    Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L (clearedExp p k F R S X d L A (quo d two)) :=
  .andI (cleared_exp_support _ _ _ _ _ _ _ _ _ _ supp)
    (.andI (cleared_exp_unit _ _ _ _ _ _ _ _ _ hp hq hF hR supp low)
      (cleared_exp_constant _ _ _ _ _ _ _ _ _ hp hq hF hR supp low))

theorem inverse_unit_series (p k F R S X d L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two)) :
    Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L (inverseCorrection p k F R S X d L A) :=
  exponential_unit_series _ _ _ _ _ _ _ _ _ hp hq hF hR
    (jet_support_scale _ _ _ _ _ _ _ supp) (jet_vanish_scale _ _ _ _ _ _ low)

#print axioms curve_unit_series
#print axioms exponential_unit_series
#print axioms inverse_unit_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
