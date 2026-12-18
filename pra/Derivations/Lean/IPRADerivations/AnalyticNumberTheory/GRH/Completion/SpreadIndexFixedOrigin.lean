import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOriginSide

/-! # Read the single Gram bound at precision zero -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open TerminalGramCompletion (subst_side)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (a : Data 1) (cut r u : PTm 1) (m : Margins)

theorem origin_at_zero (degree : a.degree = one) :
    (Γ ⊢[PRAAx] origin (compile a cut r u) r m) ↔
    (Γ ⊢[PRAAx] TerminalGramCompletion.side one (referenceAt a cut r zero zero)
      (a.rows*a.classes) a.columns r zero m.selected m.short) := by
  have e := linear_reference (Γ := Γ) a cut r u degree
  have swap : origin (compile a cut r u) r m =
      TerminalGramCompletion.side one (referenceAt a cut r u zero)
        (a.rows*a.classes) a.columns r zero m.selected m.short := by
    simp only [origin,originBound,referenceAt,rightAt,tableAt,compile,degree]
  rw [swap]
  constructor
  · intro h
    ipra_rw [e] using [subst_side]
    exact h
  · intro h
    ipra_rw [← e] using [subst_side]
    exact h

#print axioms origin_at_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
