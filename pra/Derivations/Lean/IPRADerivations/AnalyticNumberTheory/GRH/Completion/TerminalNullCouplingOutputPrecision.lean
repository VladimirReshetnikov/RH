import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBoundSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstRoom

/-! Bound both polynomials and provide the output precision with a linear increase in the input grid width. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The sparse product and all substituted monomials fit under the same bound. -/
def outputBound (Q b m d : PTm n) :=
  let T := pw (succ d) (slotCount Q b) * d
  T + T * volume Q b m
ipra_subst outputBound [subst_slotCount,subst_volume]

def outputWidth (Q b m d K : PTm n) := K + succ (outputBound Q b m d)
ipra_subst outputWidth [subst_outputBound]

theorem output_room (Q b m d K : PTm n) :
    Γ ⊢[PRAAx] lt (outputBound Q b m d) (outputWidth Q b m d K) :=
  le_add_left _ _

theorem output_label (Q b m d K i : PTm n) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] lt i (outputWidth Q b m d K) :=
  lt_of_lt_of_le hi (le_add_right _ _)

export LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid
  (additive_output_precision output_precision)

#print axioms output_room
#print axioms output_label
#print axioms additive_output_precision
#print axioms output_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
