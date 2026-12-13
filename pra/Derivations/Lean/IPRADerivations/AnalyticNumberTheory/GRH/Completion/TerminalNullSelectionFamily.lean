import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionMarked
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowFrame

/-! Apply the selector bounds to the computed raw fibre marking of
a source family. Every member uses the same table of column heights. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingMarkedPairedRows (markedSourceRows)
open TerminalSourceFamilyTable (horizon)
open TerminalSourceFamilyRowBounds (tableRowHeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Family

variable (a : Family n) (i j : PTm n) (valid : Γ ⊢[PRAAx] a.valid)
    (hi : Γ ⊢[PRAAx] lt i a.size) (hj : Γ ⊢[PRAAx] lt j a.count)

include valid hi hj

theorem selector_height :
    Γ ⊢[PRAAx] sndT (entry (a.filling i) j) ≐ tableRowHeight a.shape a.level j :=
  marked_selector_height _ _ _ _ _ _ _ _ i j valid hi hj

theorem selector_range :
    let R := markedSourceRows a.diagram a.marking a.fibres a.count i
    let h := sndT (entry (a.filling i) j)
    Γ ⊢[PRAAx] selectorRange (entry R j) h a.rank ⋏ le h (TerminalSourceFamilyTable.horizon a.shape) :=
  marked_selector_range _ _ _ _ _ _ _ _ i j valid (a.marking_valid valid) hi hj

end Family

#print axioms Family.selector_height
#print axioms Family.selector_range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
