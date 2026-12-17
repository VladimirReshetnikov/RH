import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMinors
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianLabelEvaluation

/-! # Evaluate the labels of a filling before or after selection

Assign arbitrary Gaussian rational codes to the labels of a diagram.
Selecting a minor recodes its entries, whereas evaluating its labels
directly need not give canonical codes. The two determinants agree by
equality of the recoded entries. -/

set_option autoImplicit false
set_option maxHeartbeats 860000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open TerminalFillingDiagramRows (rowLabels subst_rowLabels label_rows_at label_columns_at label_matrix_at
  label_height_at label_dimension_at diagramRowValid subst_diagramRowValid row_labels_valid)
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at selectionIn subst_selectionIn selection_in_at)
open TerminalFillingSelectedSpecialization (selectLabels subst_selectLabels selected_label_at)
open TerminalFillingProductAction (dimension subst_dimension height subst_height columnValid
  fillingValid subst_fillingValid valid_at selection_transport selectedLabelColumn
  selectedLabelColumns subst_selectedLabelColumns selected_label_column_at)
open TerminalNullFrame.MinorSubst (evaluation subst_evaluation evaluation_at fillingValue
  columnValue subst_columnValue evaluate_at minor_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def matrixBody : PTm 2 :=
  let c := entry (fstT (var 1)) (var 0)
  evaluation (sndT (var 1)) (scalarFields (fstT c) 0) (dimension c)

def matrices (D w d : PTm n) := sequence matrixBody d (pairT D w)
ipra_subst matrices

private def columnBody : PTm 2 := scalarFields (fstT (entry (var 1) (var 0))) 3

def columns (D d : PTm n) := sequence columnBody d D
ipra_subst columns

theorem matrices_at (D w d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (matrices D w d) k ≐
      evaluation w (scalarFields (fstT (entry D k)) 0) (dimension (entry D k)) := by
  refine (sequence_decode matrixBody (x := pairT D w) hk).eqTrans ?_
  ipra_eval [matrixBody,subst_evaluation,subst_scalarFields,subst_entry,subst_dimension]

theorem columns_at (D d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (columns D d) k ≐ scalarFields (fstT (entry D k)) 3 := by
  refine (sequence_decode columnBody (x := D) hk).eqTrans ?_
  ipra_eval [columnBody,subst_scalarFields,subst_entry]

theorem columns_valid (D d : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    Γ ⊢[PRAAx] diagramRowValid D (columns D d) d := by
  ipra_enter [hk] with [hd] using [diagramRowValid,subst_columns,subst_fillingValid,subst_entry,
    subst_dimension,subst_height,subst_selectionIn]
  exact selection_transport (columns_at _ _ _ hk) (.eqRefl _) (.eqRefl _) (valid_at _ _ _ hd hk).andE₂

theorem selected_determinant (w E P Q b h : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P h b) (hq : Γ ⊢[PRAAx] selectionIn Q h b) :
    Γ ⊢[PRAAx] scalarDet (evaluation w (selectLabels E P Q h) h) h ≐
      scalarDet (minorTable (evaluation w E b) P Q b h) h := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [hp,hq] using [subst_valueEqual,subst_cell,subst_evaluation,
    subst_selectLabels,subst_minorTable,subst_selectionIn]
  have p := selection_in_at hp hi
  have q := selection_in_at hq hj
  refine equal_values_of_recode_equal _ _ ?_
  refine Prf.eqTrans ?_ (recode_congr (minor_at _ _ _ _ _ _ _ hi hj p)).eqSymm
  refine Prf.eqTrans ?_ (recode_eq _ (recode_canonical _)).eqSymm
  exact recode_congr ((evaluation_at _ _ _ _ _ hi hj).eqTrans
    ((entry_congr (.eqRefl _) (selected_label_at _ _ _ _ _ _ hi hj)).eqTrans
      (evaluation_at _ _ _ _ _ p q).eqSymm))

theorem specialized_column (w c : PTm n) (hc : Γ ⊢[PRAAx] columnValid c) :
    Γ ⊢[PRAAx] columnValue w (selectedLabelColumn c) ≐
      scalarDet (minorTable (evaluation w (scalarFields (fstT c) 0) (dimension c))
        (scalarFields (fstT c) 2) (scalarFields (fstT c) 3) (dimension c) (height c)) (height c) := by
  refine Prf.eqTrans ?_ (selected_determinant _ _ _ _ _ _ hc.andE₁ hc.andE₂)
  unfold columnValue selectedLabelColumn TerminalFillingPolynomialProduct.column
  ipra_rw [fst_pair, snd_pair] using [subst_scalarDet,subst_evaluation]

theorem specialized_factor (D w P d k : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] columnValue w (entry (selectedLabelColumns (rowLabels D P d) d) k) ≐
      factor D (matrices D w d) P (columns D d) k := by
  ipra_rw [selected_label_column_at _ _ _ hk] using [subst_columnValue]
  refine (specialized_column w _ (valid_at _ _ _ (row_labels_valid D P d hd hp) hk)).eqTrans ?_
  refine minor_congr (Prf.eqTrans ?_ (matrices_at D w d k hk).eqSymm) (label_rows_at D P d k hk)
    ((label_columns_at D P d k hk).eqTrans (columns_at D d k hk).eqSymm)
    (label_dimension_at D P d k hk) (label_height_at D P d k hk)
  ipra_congr! with [label_matrix_at D P d k hk,label_dimension_at D P d k hk] using [subst_evaluation]

theorem specialized_value (D w P d : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) :
    Γ ⊢[PRAAx] fillingValue w (selectedLabelColumns (rowLabels D P d) d) d ≐
      value D (matrices D w d) P (columns D d) d := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hd,hp] using [subst_fillingValid,subst_diagramRowValid,subst_pairT,
    subst_selectedLabelColumns,subst_rowLabels,subst_matrices,subst_columns]
  exact (evaluate_at _ _ _).eqTrans
    ((specialized_factor _ _ _ _ _ hd hp hk).eqTrans (factor_at _ _ _ _ _).eqSymm)

#print axioms columns_valid
#print axioms selected_determinant
#print axioms specialized_value

end LeanProofs.IPRA.Analysis.GaussianFillingAction
