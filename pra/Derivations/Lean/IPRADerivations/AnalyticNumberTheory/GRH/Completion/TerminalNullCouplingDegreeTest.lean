import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLettersDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerDegree

/-! Read the degree of any in-range prefactor word. When there is a
first variable, its d-th power supplies a word of the full degree. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open MinorSubst (degreeWord subst_degreeWord)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefDegree (d U z : PTm n) := totalDegree (degreeCounts (succ d) z U) U
ipra_subst prefDegree [totalDegree,subst_degreeCounts]

theorem pref_word (d U z : PTm n) (h : Γ ⊢[PRAAx] lt z (pw (succ d) U)) :
    Γ ⊢[PRAAx] degreeWord d U z (prefDegree d U z) :=
  .andI (reencode_degree _ _ _ (Common.one_le_succ d) h) (.eqRefl _)

theorem full_prefactor (d U : PTm n) (h : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] degreeWord d U d d := by
  have word := letter_power_degree d U zero d h (le_refl d)
  ipra_rw [pw_zero,Common.mul_one_right] at word using [subst_degreeWord]
  exact word

#print axioms subst_prefDegree
#print axioms pref_word
#print axioms full_prefactor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
