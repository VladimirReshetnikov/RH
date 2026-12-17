import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisFibreLabel
import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingAction
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingUpdate

/-! # A simultaneous substitution on a cell diagram

Take one rational matrix per colour. A label determines the appropriate
matrix, the whole fibre of rows, and the two local coordinates. Assign
it the corresponding entry of the matrix product. This single vector
therefore evaluates every column, including those sharing variables. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.FibreLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields scalarDot subst_scalarDot)
open GaussianFillingAction (matrices matrices_at subst_matrices labelUpdate updatedTable updatedRow)
open RationalFillingAction (lift lift_at subst_lift)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open TerminalNullFrame.MinorSubst (evaluation subst_evaluation)
open TerminalDiagramRadix (diagramLabelCount subst_diagramLabelCount)
open TerminalFillingProductAction (dimension subst_dimension)
open TerminalSourceFamilyTable (columns subst_columns columnColours subst_columnColours)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram cell_label_at
  cell_dimension_at cell_field_at labelMatrix subst_labelMatrix)
open SourceCoefficientReductionFibre (fibreRows fibreSize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def colourBody : PTm 2 :=
  entry (sndT (var 1)) (entry (columnColours (fstT (var 1))) (var 0))

def byColour (S A : PTm n) := sequence colourBody (columns S) (pairT S A)
ipra_subst byColour

theorem by_colour_at (S A j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] entry (byColour S A) j ≐ entry A (entry (columnColours S) j) := by
  refine (sequence_decode colourBody (x := pairT S A) hj).eqTrans ?_
  ipra_eval [colourBody,subst_entry,subst_columnColours]

def update (S q A w x : PTm n) :=
  let b := size S q x
  scalarDot (matrix (entry A (colour S x)) b b)
    (evaluation w (labelMatrix (rows S q x) b) b) b (index S x) (sndT x)
ipra_subst update

private def updateBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  update (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def assign (S q c A w : PTm n) :=
  sequence updateBody (diagramLabelCount (cellDiagram S q c)) (pairT (pairT S q) (pairT A w))
ipra_subst assign

theorem assign_at (S q c A w x : PTm n)
    (hx : Γ ⊢[PRAAx] lt x (diagramLabelCount (cellDiagram S q c))) :
    Γ ⊢[PRAAx] entry (assign S q c A w) x ≐ update S q A w x := by
  refine (sequence_decode updateBody (x := pairT (pairT S q) (pairT A w)) hx).eqTrans ?_
  ipra_eval [updateBody,subst_update]

theorem update_at (S q A w j r k : PTm n) (hr : Γ ⊢[PRAAx] lt r (fibreSize S q j)) :
    let b := fibreSize S q j
    Γ ⊢[PRAAx] update S q A w (label S q j r k) ≐
      scalarDot (matrix (entry A (entry (columnColours S) j)) b b)
        (evaluation w (labelMatrix (fibreRows S q j) b) b) b r k := by
  dsimp only [update]
  ipra_rw [size_at S q j r k hr, colour_at S q j r k hr, rows_at S q j r k hr,
    index_at S q j r k hr, column_at S q j r k]
    using [subst_scalarDot,subst_matrix,subst_evaluation,subst_labelMatrix,subst_entry]

theorem lifted_at (S q c A j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    let b := fibreSize S q j
    Γ ⊢[PRAAx] entry (lift (cellDiagram S q c) (byColour S A) (columns S)) j ≐
      matrix (entry A (entry (columnColours S) j)) b b := by
  refine (lift_at _ _ hj).eqTrans ?_
  unfold RationalFillingAction.size
  ipra_rw [by_colour_at S A j hj, cell_dimension_at S q c j hj] using [subst_matrix]

theorem evaluated_at (S q c w j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    let b := fibreSize S q j
    Γ ⊢[PRAAx] entry (matrices (cellDiagram S q c) w (columns S)) j ≐
      evaluation w (labelMatrix (fibreRows S q j) b) b := by
  refine (matrices_at _ _ _ _ hj).eqTrans ?_
  ipra_congr! with [cell_field_at S q c j 0 hj, cell_dimension_at S q c j hj] using [subst_evaluation]

theorem assignment_at (S q c A w j r k : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (hr : Γ ⊢[PRAAx] lt r (dimension (entry (cellDiagram S q c) j)))
    (hk : Γ ⊢[PRAAx] lt k (dimension (entry (cellDiagram S q c) j))) :
    let D := cellDiagram S q c
    let d := columns S
    Γ ⊢[PRAAx] entry (assign S q c A w) (cell (scalarFields (fstT (entry D j)) 0) r k) ≐
      scalarDot (entry (lift D (byColour S A) d) j) (entry (matrices D w d) j)
        (dimension (entry D j)) r k := by
  have dim := cell_dimension_at S q c j hj
  have r' := lt_congr (.eqRefl r) dim hr
  have k' := lt_congr (.eqRefl k) dim hk
  refine (entry_congr (.eqRefl _) (cell_label_at S q c j r k hj r' k')).eqTrans
    ((assign_at S q c A w _ (label_lt S q c j r k hj r' k')).eqTrans
      ((update_at S q A w j r k r').eqTrans ?_))
  ipra_rw [lifted_at S q c A j hj, evaluated_at S q c w j hj, dim] using [subst_scalarDot]

theorem updates (S q c A w : PTm n) :
    let D := cellDiagram S q c
    let d := columns S
    Γ ⊢[PRAAx] GaussianFillingAction.updates D (lift D (byColour S A) d) w (assign S q c A w) d := by
  intro D d
  unfold GaussianFillingAction.updates labelUpdate updatedTable updatedRow D d
  ipra_enter [hj,hr,hk] using [subst_cellDiagram,subst_columns,subst_lift,subst_byColour,subst_assign,
    subst_dimension,subst_entry,subst_cell,subst_scalarDot,subst_scalarFields,subst_matrices]
  exact assignment_at _ _ _ _ _ _ _ _ hj hr hk

#print axioms updates
#print axioms by_colour_at
#print axioms update_at
#print axioms assignment_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.FibreLabel
