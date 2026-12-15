import IPRADerivations.Algebra.FiniteSeries.ClearedExponentialLaws
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient
import IPRADerivations.Algebra.FiniteSeries.TaylorConstant

/-! # The split curve and the corrected factor start at one

The first Taylor coefficient is the fourth entry in the initial row.
Both exponential factors have constant coefficient one by their
order bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1810000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_curve_constant (p k F R S d L a h B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (ord : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (FiniteSeries.wordBlock d L)) :
    Γ ⊢[PRAAx] entry (splitCurve p k F R S d L a h B) zero ≐ coeffUnit (pw p k) F R S := by
  have hB := Common.one_le_of_pos (FiniteSeries.word_block_pos (Γ := Γ) d L)
  have hN : Γ ⊢[PRAAx] le one (wordLength d L) := Common.one_le_mul _ _ hB (Common.one_le_succ d)
  refine jet_mul_unit_at_zero _ _ _ _ _ _ _ hq hF hR hN ?_ ?_
  · exact taylor_constant _ _ _ _ _ _ _ _ _ hq hF hR hN
      (readT_row (cleared_curve_initial _ _ _ _ _ _ _ _ hp hq hF hR))
      (jet_vanish_weaken _ _ _ _ _ _ ord hB)
  · exact cleared_exp_constant _ _ _ _ _ _ _ _ _ hp hq hF hR
      (quadratic_support _ _ _ _ _ _ _ _ form)
      (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ ord))

def correctedCurve (p k F R S X d L a h B A : PTm n) :=
  removeExponential p k F R S X d L (curveAtForm p k F R S X d L a h B) A
ipra_subst correctedCurve [subst_removeExponential,subst_curveAtForm]

theorem corrected_curve_constant (p k F R S X d L a h B A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (ord : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (FiniteSeries.wordBlock d L)) :
    Γ ⊢[PRAAx] entry (correctedCurve p k F R S X d L a h B A) zero ≐ coeffUnit (pw p k) F R S := by
  have hB := Common.one_le_of_pos (FiniteSeries.word_block_pos (Γ := Γ) d L)
  have hN : Γ ⊢[PRAAx] le one (wordLength d L) := Common.one_le_mul _ _ hB (Common.one_le_succ d)
  refine jet_mul_unit_at_zero _ _ _ _ _ _ _ hq hF hR hN ?_ ?_
  · exact split_curve_constant _ _ _ _ _ _ _ _ _ _ hp hq hF hR
      (jet_support_act _ _ _ _ _ _ _ _ _ form) (jet_vanish_act _ _ _ _ _ _ _ _ ord)
  · exact cleared_exp_constant _ _ _ _ _ _ _ _ _ hp hq hF hR
      (jet_support_scale _ _ _ _ _ _ _ supp) (jet_vanish_scale _ _ _ _ _ _ low)

#print axioms split_curve_constant
#print axioms corrected_curve_constant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
