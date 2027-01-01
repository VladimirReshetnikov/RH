import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPairedLabels
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSelectedRange

/-! All selected minors on a paired diagram use labels below the common bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingDiagramRows (diagramRowValid rowLabels increasingFillings diagramPolynomials)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount selectedLabelColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d M R y P i : PTm n} {g : PTm 2}

theorem paired_bounds (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] dimensions D d R) :
    Γ ⊢[PRAAx] labelBounds (paired g D d R y) d (pairedBound M R) := by
  unfold labelBounds labelBoundsAt
  ipra_enter [hk,hi,hj] with [c,h] using [subst_covers,subst_dimensions,subst_pairedBound,subst_paired,
    subst_dimension,subst_entry,subst_slotLabel]
  exact paired_lt c h hk
    (lt_congr (.eqRefl _) (paired_dimension g _ _ hk) hi)
    (lt_congr (.eqRefl _) (paired_dimension g _ _ hk) hj)

theorem paired_selected_range (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] dimensions D d R)
    (hp : Γ ⊢[PRAAx] diagramRowValid (paired g D d R y) P d) :
    Γ ⊢[PRAAx] columnsLabelRange
      (selectedLabelColumns (rowLabels (paired g D d R y) P d) d) d (pairedBound M R) :=
  selected_range (paired_valid g R y hd) (paired_bounds c h) hp

theorem paired_range (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] dimensions D d R)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let L := paired g D d R y
    Γ ⊢[PRAAx] columnsLabelRange
      (entry (diagramPolynomials L (increasingFillings L d) d (retainedFillingCount L d)) i) d
      (pairedBound M R) :=
  retained_range (paired_valid g R y hd) (paired_bounds c h)
    (lt_congr (.eqRefl _) (paired_count g D d R y).eqSymm hi)

#print axioms paired_bounds
#print axioms paired_selected_range
#print axioms paired_range

end LeanProofs.IPRA.Analysis.GaussianFillingAction
