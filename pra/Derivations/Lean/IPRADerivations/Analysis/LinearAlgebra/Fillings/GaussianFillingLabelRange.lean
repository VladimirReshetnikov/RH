import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabels
import IPRADerivations.Analysis.Polynomials.Determinants.ColumnLabelBounds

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
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields)
open SourceCoefficientReductionPivotLayout (columnsLabelRange columnLabelRange columnLabelRangeAt
  subst_columnsLabelRange)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid rowLabels subst_rowLabels
  row_labels_valid label_dimension_at label_matrix_at same_shape_at decoded_valid increasingFillings
  increasing_filling_at diagramPolynomials diagram_polynomial_at)
open TerminalFillingMinorAction (selection_in_at)
open TerminalFillingProductAction (dimension height fillingValid subst_fillingValid valid_at
  retainedFillingCount selectedLabelColumns subst_selectedLabelColumns selected_label_column_at)
open TerminalFillingSelectedSpecialization (selectLabels selected_label_at)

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

private theorem selected_lt (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] diagramRowValid (labelled g D E d M y) P d) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (sndT (entry (selectedLabelColumns (rowLabels (labelled g D E d M y) P d) d) k)))
    (hj : Γ ⊢[PRAAx] lt j (sndT (entry (selectedLabelColumns (rowLabels (labelled g D E d M y) P d) d) k))) :
    Γ ⊢[PRAAx] lt (cell (fstT (entry (selectedLabelColumns (rowLabels (labelled g D E d M y) P d) d) k)) i j)
      (coordinateCount E M) := by
  let L := labelled g D E d M y
  let F := rowLabels L P d
  let a := entry F k
  let A := scalarFields (fstT a) 0
  let R := scalarFields (fstT a) 2
  let C := scalarFields (fstT a) 3
  have ok := valid_at _ _ _ (row_labels_valid L P d (labelled_valid g E M y hd) hp) hk
  have m := (label_dimension_at L P d k hk).eqTrans
    (same_shape_at _ _ _ _ (labelled_shape g D E d M y) hk).andE₁
  have read := selected_label_column_at F d k hk
  have top := (congrSnd read).eqTrans (snd_pair (selectLabels A R C (height a)) (height a))
  have left := lt_congr (.eqRefl i) top hi
  have right := lt_congr (.eqRefl j) top hj
  have head := (congrFst read).eqTrans (fst_pair (selectLabels A R C (height a)) (height a))
  ipra_rw [head,selected_label_at A R C _ _ _ left right,label_matrix_at L P d k hk] using [subst_cell]
  exact labelled_lt c h hk (lt_congr (.eqRefl _) m (selection_in_at ok.andE₁ left))
    (lt_congr (.eqRefl _) m (selection_in_at ok.andE₂ right))

theorem labelled_selected_range (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hp : Γ ⊢[PRAAx] diagramRowValid (labelled g D E d M y) P d) :
    Γ ⊢[PRAAx] columnsLabelRange
      (selectedLabelColumns (rowLabels (labelled g D E d M y) P d) d) d (coordinateCount E M) := by
  unfold columnsLabelRange columnLabelRange columnLabelRangeAt
  ipra_enter [hk,hi,hj] with [hd,c,h,hp] using [subst_fillingValid,subst_covers,subst_assignedDimensions,
    subst_diagramRowValid,subst_labelled,subst_rowLabels,subst_selectedLabelColumns,subst_coordinateCount]
  exact selected_lt c h hd hp hk hi hj

theorem labelled_range (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let L := labelled g D E d M y
    Γ ⊢[PRAAx] columnsLabelRange
      (entry (diagramPolynomials L (increasingFillings L d) d (retainedFillingCount L d)) i) d
      (coordinateCount E M) := by
  intro L
  have kept := lt_congr (.eqRefl _) (labelled_count g D E d M y).eqSymm hi
  ipra_rw [diagram_polynomial_at L (increasingFillings L d) d _ i kept,
    increasing_filling_at L d i kept] using [subst_columnsLabelRange,subst_selectedLabelColumns,subst_rowLabels]
  exact labelled_selected_range hd c h (decoded_valid _ _ _ (labelled_valid g E M y hd))

#print axioms labelled_lt
#print axioms labelled_selected_range
#print axioms labelled_range

end LeanProofs.IPRA.Analysis.GaussianFillingAction
