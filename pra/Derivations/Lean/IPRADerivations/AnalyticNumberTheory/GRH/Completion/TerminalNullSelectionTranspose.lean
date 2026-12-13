import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeCells

/-! Changing which axis indexes the selected global rows gives a
transpose on the entire square, including at zero height. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selection_transposed (U R h : PTm n) :
    Γ ⊢[PRAAx] transposed (selectedDirections U R h) (directedSelection U R h) h := by
  unfold transposed transposedRow
  ipra_enter [ha,hi] using [subst_selectedDirections,subst_directedSelection,subst_cell]
  exact (selected_directions_at _ _ _ _ _ ha hi).eqTrans
    (directed_selection_at _ _ _ _ _ hi ha).eqSymm

#print axioms selection_transposed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
