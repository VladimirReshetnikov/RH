import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingDiagramRows
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalWeylCoefficientSplit

/-!
# Literal factors of the compact expansion on a fixed diagram

Specializing a marked filling preserves the retained word at each
compact ordinal. The left product therefore uses the original
identity minors for exactly the same increasing filling.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramFactors

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct (product_congr_bounded)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet subst_scalarDet)
open LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion
  (choiceProduct choiceData subst_choiceData digit_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open TerminalFillingProductAction
  (dimension height sameColumnShape evaluatedLabelColumns subst_evaluatedLabelColumns
    evaluated_labels_same_shape evaluated_field_at fillingRadix subst_fillingRadix filling_radix_of_shape
    retainedFillingCount subst_retainedFillingCount retained_count_of_shape
    retainedFillingWord subst_retainedFillingWord retained_word_of_shape identityFillingTerm compact_identity_minor_at
    rightFillingTerm compact_right_minor_at fillingValid subst_fillingValid valid_at
    selectedLabelColumns subst_selectedLabelColumns selectedLabelColumn selected_label_column_at)
open TerminalFillingDiagramRows
  (rowLabels subst_rowLabels row_label_shape label_rows_at label_columns_at label_matrix_at decodedFilling subst_decodedFilling
    decoded_filling_at diagramHeights subst_diagramHeights height_at same_shape_at same_shape_trans
    decoded_valid diagram_row_at)
open TerminalFillingMinorAction (minorTable subst_minorTable)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable)
open TerminalFillingPolynomialProduct (fillingValue scalar_column_at)
open TerminalFillingSelectedSpecialization (selectLabels subst_selectLabels selected_specialization)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalWeylCoefficientSplit
  (identityMinor subst_identityMinor identityFilling identity_filling_body_at)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evaluatedDiagram (D P b d z : PTm n) : PTm n :=
  evaluatedLabelColumns (rowLabels D P d) b d z

ipra_subst evaluatedDiagram [subst_evaluatedLabelColumns,subst_rowLabels]

theorem diagram_shape (D P b d z : PTm n) :
    Γ ⊢[PRAAx] sameColumnShape (evaluatedDiagram D P b d z) D d :=
  same_shape_trans _ _ _ d (evaluated_labels_same_shape _ b d z) (row_label_shape D P d)

private theorem decoded_column_of_shape (A D d u k : PTm n)
    (hs : Γ ⊢[PRAAx] sameColumnShape A D d)
    (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount A d)) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx]
      digitRows (dimension (entry A k)) (height (entry A k))
        (digit (fillingRadix A d) (retainedFillingWord A d u) k) ≐ entry (decodedFilling D d u) k := by
  have shape := same_shape_at A D d k hs hk
  have sameDigit := digit_congr (filling_radix_of_shape A D d hs) (retained_word_of_shape A D d u hs hu)
    (.eqRefl k)
  refine Prf.eqTrans ?_ (decoded_filling_at D d u k hk).eqSymm
  ipra_congr (digitRows (var 0) (var 1) (var 2) : PTm 3) with [shape.andE₁,shape.andE₂,sameDigit]

/-- The compact left product is the literal identity product of the marked and decoded fillings. -/
theorem marked_identity_product (D P b d z u : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) :
    let A := evaluatedDiagram D P b d z
    Γ ⊢[PRAAx] choiceProduct identityFillingTerm (fillingRadix A d) d (retainedFillingWord A d u) A ≐
      identityFilling P (decodedFilling D d u) (diagramHeights D d) d := by
  have ord := hu.shift
  refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp [-LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion.choice_entry, Fm.shift, Syn.shift] at ord ⊢
  let A := evaluatedDiagram (Syn.shift D) (Syn.shift P) (Syn.shift b) (Syn.shift d) (Syn.shift z)
  refine (compact_identity_minor_at A _ _ (var 0)
      (lt_congr (.eqRefl _) (retained_count_of_shape A _ _ (diagram_shape _ _ _ _ _)).eqSymm ord.wk)
      Prf.hyp0).eqTrans
    (Prf.eqTrans ?_ (identity_filling_body_at _ _ _ (var 0)).eqSymm)
  ipra_congr (identityMinor (var 0) (var 1) (var 2) : PTm 3) with
    [(evaluated_field_at (rowLabels _ _ _) _ _ _ (var 0) 2 Prf.hyp0).eqTrans (label_rows_at _ _ _ (var 0) Prf.hyp0),
      decoded_column_of_shape A _ _ _ (var 0) (diagram_shape _ _ _ _ _)
        (lt_congr (.eqRefl _) (retained_count_of_shape A _ _ (diagram_shape _ _ _ _ _)).eqSymm ord.wk) Prf.hyp0,
      (same_shape_at A _ _ (var 0) (diagram_shape _ _ _ _ _) Prf.hyp0).andE₂.eqTrans (height_at _ _ (var 0) Prf.hyp0).eqSymm]
    using [A, evaluatedDiagram, Syn.shift]

private theorem right_factor_at (D P b d z u k : PTm n) (hv : Γ ⊢[PRAAx] fillingValid D d)
    (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) (hk : Γ ⊢[PRAAx] lt k d) :
    let A := evaluatedDiagram D P b d z
    let F := selectedLabelColumns (rowLabels D (decodedFilling D d u) d) d
    Γ ⊢[PRAAx] inst2 (LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion.choiceBody rightFillingTerm)
        k (choiceData (fillingRadix A d) (retainedFillingWord A d u) A) ≐
      inst2 TerminalFillingPolynomialProduct.scalarBody k (pairT F (pairT b z)) := by
  let A := evaluatedDiagram D P b d z
  let c := entry D k
  let N := dimension c
  let h := height c
  let E := scalarFields (fstT c) 0
  let Q := scalarFields (fstT c) 3
  let F := rowLabels D (decodedFilling D d u) d
  let R := entry (decodedFilling D d u) k
  let X := selectLabels E R Q h
  have shape := diagram_shape (Γ := Γ) D P b d z
  have kept := lt_congr (.eqRefl u) (retained_count_of_shape A D d shape).eqSymm hu
  have size := same_shape_at A D d k shape hk
  have rows := decoded_column_of_shape A D d u k shape kept hk
  have label := label_matrix_at (Γ := Γ) D P d k hk
  have dim := TerminalFillingDiagramRows.label_dimension_at (Γ := Γ) D P d k hk
  have B : Γ ⊢[PRAAx] scalarFields (fstT (entry A k)) 1 ≐ scalarTable E b N z := by
    refine (evaluated_field_at (Γ := Γ) (rowLabels D P d) b d z k 1 hk).eqTrans ?_
    ipra_congr (scalarTable (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [label,.eqRefl b,dim,.eqRefl z]
  have cols : Γ ⊢[PRAAx] scalarFields (fstT (entry A k)) 3 ≐ scalarFields (fstT (entry D k)) 3 :=
    (evaluated_field_at (Γ := Γ) (rowLabels D P d) b d z k 3 hk).eqTrans (label_columns_at D P d k hk)
  have raw : Γ ⊢[PRAAx] scalarDet (minorTable (scalarFields (fstT (entry A k)) 1)
        (digitRows (dimension (entry A k)) (height (entry A k))
          (digit (fillingRadix A d) (retainedFillingWord A d u) k))
        (scalarFields (fstT (entry A k)) 3) (dimension (entry A k)) (height (entry A k)))
      (height (entry A k)) ≐ scalarDet (minorTable (scalarTable E b N z) (entry (decodedFilling D d u) k)
        (scalarFields (fstT (entry D k)) 3) (dimension (entry D k)) (height (entry D k))) (height (entry D k)) := by
    ipra_congr (scalarDet (minorTable (var 0) (var 1) (var 2) (var 3) (var 4)) (var 4) : PTm 5)
      with [B,rows,cols,size.andE₁,size.andE₂]
  have spec := selected_specialization E R Q b N h z
    (diagram_row_at D (decodedFilling D d u) d k (decoded_valid D d u hv) hk) (valid_at D d k hv hk).andE₂
  have columnEq : Γ ⊢[PRAAx] selectedLabelColumn (entry F k) ≐ pairT X h := by
    unfold selectedLabelColumn TerminalFillingPolynomialProduct.column
    ipra_congr (pairT (selectLabels (var 0) (var 1) (var 2) (var 3)) (var 3) : PTm 4)
      with [label_matrix_at D (decodedFilling D d u) d k hk,
        label_rows_at D (decodedFilling D d u) d k hk,
        label_columns_at D (decodedFilling D d u) d k hk,
        TerminalFillingDiagramRows.label_height_at D (decodedFilling D d u) d k hk]
  have selected := (selected_label_column_at F d k hk).eqTrans columnEq
  have right : Γ ⊢[PRAAx] scalarDet (scalarTable (fstT (entry (selectedLabelColumns F d) k)) b
        (sndT (entry (selectedLabelColumns F d) k)) z) (sndT (entry (selectedLabelColumns F d) k)) ≐
      scalarDet (scalarTable X b h z) h := by
    ipra_congr (scalarDet (scalarTable (var 0) (var 1) (var 2) (var 3)) (var 2) : PTm 4)
      with [selected.fstE,.eqRefl b,selected.sndE,.eqRefl z]
  exact (compact_right_minor_at A d u k kept hk).eqTrans
    (raw.eqTrans (spec.eqTrans ((scalar_column_at (selectedLabelColumns F d) b k z).eqTrans right).eqSymm))

/-- The compact right product is the value of the literal decoded filling polynomial at the grid point. -/
theorem decoded_right_product (D P b d z u : PTm n) (hv : Γ ⊢[PRAAx] fillingValid D d)
    (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) :
    let A := evaluatedDiagram D P b d z
    let F := selectedLabelColumns (rowLabels D (decodedFilling D d u) d) d
    Γ ⊢[PRAAx] choiceProduct rightFillingTerm (fillingRadix A d) d (retainedFillingWord A d u) A ≐
      fillingValue F b d z := by
  have hs := hv.shift; have ord := hu.shift
  refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp [-LeanProofs.IPRA.Analysis.GaussianRationalTupleExpansion.choice_entry, Fm.shift, Syn.shift] at hs ord ⊢
  exact right_factor_at _ _ _ _ _ _ (var 0) hs.wk ord.wk Prf.hyp0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramFactors
