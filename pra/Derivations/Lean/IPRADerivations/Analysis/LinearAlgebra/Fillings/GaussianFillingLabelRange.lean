import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabels
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSelectedRange

/-! # Variable count for labelled products of minors

Only the entries of the group matrices are needed as variables. This
bound applies after arbitrary valid row selections and in particular
to every retained increasing filling. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalarFields)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingDiagramRows (diagramRowValid rowLabels same_shape_at increasingFillings diagramPolynomials)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount selectedLabelColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E d M y P k i j : PTm n} {g : PTm 2}

theorem labelled_lt (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    Γ ⊢[PRAAx] lt (cell (scalarFields (fstT (entry (labelled g D E d M y) k)) 0) i j)
      (coordinateCount E M) := by
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  have m := assigned_dimension_at h hk
  exact lt_congr (labelled_at c h hk hi hj).eqSymm (.eqRefl _)
    (coordinateIndex_lt hp (lt_congr (.eqRefl _) m hi) (lt_congr (.eqRefl _) m hj))

theorem labelled_bounds (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] labelBounds (labelled g D E d M y) d (coordinateCount E M) := by
  unfold labelBounds labelBoundsAt
  ipra_enter [hk,hi,hj] with [c,h] using [subst_covers,subst_assignedDimensions,subst_coordinateCount,subst_labelled,
    subst_dimension,subst_entry,subst_slotLabel]
  exact labelled_lt c h hk
    (lt_congr (.eqRefl _) (same_shape_at _ _ _ _ (labelled_shape g _ _ _ _ _) hk).andE₁ hi)
    (lt_congr (.eqRefl _) (same_shape_at _ _ _ _ (labelled_shape g _ _ _ _ _) hk).andE₁ hj)

theorem labelled_selected_range (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hp : Γ ⊢[PRAAx] diagramRowValid (labelled g D E d M y) P d) :
    Γ ⊢[PRAAx] columnsLabelRange
      (selectedLabelColumns (rowLabels (labelled g D E d M y) P d) d) d (coordinateCount E M) :=
  selected_range (labelled_valid g E M y hd) (labelled_bounds c h) hp

theorem labelled_range (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let L := labelled g D E d M y
    Γ ⊢[PRAAx] columnsLabelRange
      (entry (diagramPolynomials L (increasingFillings L d) d (retainedFillingCount L d)) i) d
      (coordinateCount E M) :=
  retained_range (labelled_valid g E M y hd) (labelled_bounds c h)
    (lt_congr (.eqRefl _) (labelled_count g D E d M y).eqSymm hi)

#print axioms labelled_lt
#print axioms labelled_bounds
#print axioms labelled_selected_range
#print axioms labelled_range

end LeanProofs.IPRA.Analysis.GaussianFillingAction
