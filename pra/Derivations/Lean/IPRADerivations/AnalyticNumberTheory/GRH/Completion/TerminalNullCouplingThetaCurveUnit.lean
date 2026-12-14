import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveConstant

/-! # Word support and the unit law for the corrected curve

The split curve and the inverse exponential both preserve the word
mask. For the right unit law it suffices to check the last factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem corrected_curve_support (p k F R S X d L a h B A : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L)
      (correctedCurve p k F R S X d L a h B A) :=
  jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _)
    (split_curve_support _ _ _ _ _ _ _ _ _ _ (jet_support_act _ _ _ _ _ _ _ _ _ form))
    (cleared_exp_support _ _ _ _ _ _ _ _ _ _ (jet_support_scale _ _ _ _ _ _ _ supp))

theorem corrected_curve_unit (p k F R S X d L a h B A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let Y := correctedCurve p k F R S X d L a h B A
    Γ ⊢[PRAAx] jetMul q F R S N Y (jetUnit q F R S N) ≐ Y := by
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_)
  exact cleared_exp_unit _ _ _ _ _ _ _ _ _ hp hq hF hR
    (jet_support_scale _ _ _ _ _ _ _ supp) (jet_vanish_scale _ _ _ _ _ _ low)

#print axioms corrected_curve_support
#print axioms corrected_curve_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
