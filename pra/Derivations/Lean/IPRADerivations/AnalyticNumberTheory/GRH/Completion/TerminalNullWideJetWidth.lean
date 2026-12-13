import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeWidth

/-! Use the larger of the determinant horizon and the full radix box. Clipping the latter now loses no terms. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

def fullWidth (d U J : PTm n) := J + monus (pw (succ d) U) J
ipra_subst fullWidth

theorem full_width_source (d U J : PTm n) :
    Γ ⊢[PRAAx] le J (fullWidth d U J) := le_add_right _ _

theorem full_width_radix (d U J : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ d) U) (fullWidth d U J) := by
  ipra_cases (lt_or_le (pw (succ d) U) J) as [small,large]
  · exact le_trans (le_of_lt small) (full_width_source _ _ _)
  · exact le_congr (.eqRefl _) (eq_add_of_le large) (le_refl _)

theorem full_width_clip (d U J : PTm n) :
    Γ ⊢[PRAAx] MinorSubst.sourceWidth d U (fullWidth d U J) ≐ pw (succ d) U :=
  Common.monus_monus_of_le (full_width_radix _ _ _)

#print axioms full_width_source
#print axioms full_width_radix
#print axioms full_width_clip

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
