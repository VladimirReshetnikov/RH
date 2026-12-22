import IPRADerivations.Algebra.PolynomialWords.PowerGridPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnLabel

/-! The degree bounds for both polynomials give an output width independent of the number of source variables. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One label width per unit of total degree suffices for both the sparse
product and each source monomial retained by the projection. -/
def outputBound (Q b d : PTm n) := pw (succ d) (slotCount Q b) * d
ipra_subst outputBound [subst_slotCount]

def outputWidth (Q b d K : PTm n) := K + succ (outputBound Q b d)
ipra_subst outputWidth [subst_outputBound]

theorem output_room (Q b d K : PTm n) :
    Γ ⊢[PRAAx] lt (outputBound Q b d) (outputWidth Q b d K) :=
  le_add_left _ _

theorem output_label (Q b d K i : PTm n) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] lt i (outputWidth Q b d K) :=
  lt_of_lt_of_le hi (le_add_right _ _)

export LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid
  (additive_output_precision output_precision)

#print axioms output_room
#print axioms output_label
#print axioms additive_output_precision
#print axioms output_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
