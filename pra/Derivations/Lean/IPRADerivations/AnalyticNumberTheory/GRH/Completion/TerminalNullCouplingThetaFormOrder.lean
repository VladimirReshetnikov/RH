import IPRADerivations.Algebra.FiniteSeries.FormOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution

/-! A network form has no coefficients in the degree-zero block.
This holds for every matrix, even at truncation degree zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem network_form_vanish (p I R S d L M h : PTm n) :
    Γ ⊢[PRAAx] jetVanish p I (wordLength d L)
      (networkForm p I R S d L M h) (FiniteSeries.wordBlock d L) := by
  unfold networkForm
  refine linear_form_vanish _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hu] using [subst_wordLength,subst_variableTable,subst_wordBlock]
  ipra_scope u sh Δ shifting [p,I,d,L]
  ipra_rw [variable_at p' I' d' L' u hu] using [subst_jetVanish]
  have low := word_monomial_vanish (Γ := Δ) p' I' d' L' (pw (succ d') u) one
    (unit (monicPacket p' I' zero zero))
  ipra_rw [Common.mul_one_right] at low using [subst_jetVanish]
  exact low

#print axioms network_form_vanish

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
