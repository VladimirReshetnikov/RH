import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingDiagramFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGridReverse
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSubspaceSupport

/-!
# The literal reverse action of the marked filling diagram

At each grid point, the indexed product of the original identity
minor and the increasing filling value is the corresponding compact
Cauchy–Binet summand. This gives the whole scalar matrix product.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramGrid

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData subst_scalarData scalar_body_at)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell right_map_row_at)
open GaussianRationalFiberVandermonde (row subst_row table table_row)
open GaussianRationalRowSpan (rowCombination subst_rowCombination)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalRowSubspaceSupport (generated_sequence_eq)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingDiagramFactors (evaluatedDiagram subst_evaluatedDiagram diagram_shape
  marked_identity_product decoded_right_product)
open TerminalFillingDiagramRows
  (diagramRowValid subst_diagramRowValid row_labels_valid rowLabels subst_rowLabels
    increasingFillings subst_increasingFillings increasing_filling_at decodedFilling
    diagramHeights subst_diagramHeights diagramPolynomials subst_diagramPolynomials diagram_polynomial_at)
open TerminalFillingGridReverse (gridExpansion coefficient_reverse_of_grid)
open TerminalFillingPaddedCoefficients (fillingGrid subst_fillingGrid filling_grid_at)
open TerminalFillingPolynomialProduct (fillingValue subst_fillingValue)
open TerminalFillingPolynomialRows (coefficientTable commonHorizon subst_commonHorizon)
open TerminalFillingValueRows (valueRows value_rows_rank)
open TerminalFillingProductAction
  (fillingValid subst_fillingValid selectedLabelColumns subst_selectedLabelColumns
    retainedFillingCount subst_retainedFillingCount retained_count_of_shape
    compactActionBody compactActionData subst_compactActionData compactIdentityActionSum compact_summand_at
    evaluated_labels_identity_expansion identity_action_compact)
open TerminalWeylCoefficientSplit
  (splitting subst_splitting splitting_at identityFilling subst_identityFilling coefficientAgreement equalRow
    coefficient_split fillingCoordinates)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

def increasingPolynomials (D d : PTm n) : PTm n :=
  diagramPolynomials D (increasingFillings D d) d (retainedFillingCount D d)

ipra_subst increasingPolynomials [subst_diagramPolynomials,subst_increasingFillings,subst_retainedFillingCount]

def identityMatrix (D P d count : PTm n) : PTm n :=
  splitting P (increasingFillings D d) (diagramHeights D d) d count (retainedFillingCount D d)

ipra_subst identityMatrix [subst_splitting,subst_increasingFillings,subst_diagramHeights,subst_retainedFillingCount]

private theorem literal_identity_at (D P d count i u : PTm n)
    (hi : Γ ⊢[PRAAx] lt i count) (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (identityMatrix D P d count) i u ≐
      identityFilling (entry P i) (decodedFilling D d u) (diagramHeights D d) d := by
  refine (splitting_at P (increasingFillings D d) (diagramHeights D d) d count
    (retainedFillingCount D d) i u hi hu).eqTrans ?_
  ipra_congr (identityFilling (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl _,increasing_filling_at D d u hu,.eqRefl _, .eqRefl _]

private theorem literal_value_at (D b d H u j : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) (hj : Γ ⊢[PRAAx] lt j (succ H)) :
    Γ ⊢[PRAAx] cell (fillingGrid (increasingPolynomials D d) b d (retainedFillingCount D d) H) u j ≐
      fillingValue (selectedLabelColumns (rowLabels D (decodedFilling D d u) d) d) b d (gridPoint j) := by
  let F := increasingPolynomials D d
  let R := retainedFillingCount D d
  have poly := diagram_polynomial_at (Γ := Γ) D (increasingFillings D d) d R u hu
  have selected : Γ ⊢[PRAAx] entry F u ≐ selectedLabelColumns (rowLabels D (decodedFilling D d u) d) d := by
    refine poly.eqTrans ?_
    ipra_congr (selectedLabelColumns (rowLabels (var 0) (var 1) (var 2)) (var 2) : PTm 3)
      with [.eqRefl D,increasing_filling_at D d u hu,.eqRefl d]
  refine (filling_grid_at F b d R H u j hu hj).eqTrans ?_
  ipra_congr (fillingValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [selected,.eqRefl b,.eqRefl d,.eqRefl (gridPoint j)]

private theorem sum_term_at (D P b d count H i j u : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hi : Γ ⊢[PRAAx] lt i count)
    (hj : Γ ⊢[PRAAx] lt j (succ H)) (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) :
    let A := evaluatedDiagram D (entry P i) b d (gridPoint j)
    let S := identityMatrix D P d count
    let V := fillingGrid (increasingPolynomials D d) b d (retainedFillingCount D d) H
    Γ ⊢[PRAAx] inst2 compactActionBody u (compactActionData A d) ≐
      inst2 GaussianRationalMatrixFiniteSums.scalarBody u (scalarData S V i j) := by
  let A := evaluatedDiagram D (entry P i) b d (gridPoint j)
  let S := identityMatrix D P d count
  let V := fillingGrid (increasingPolynomials D d) b d (retainedFillingCount D d) H
  have left := (marked_identity_product D (entry P i) b d (gridPoint j) u hu).eqTrans
    (literal_identity_at D P d count i u hi hu).eqSymm
  have right := (decoded_right_product D (entry P i) b d (gridPoint j) u hv hu).eqTrans
    (literal_value_at D b d H u j hu hj).eqSymm
  exact (compact_summand_at A d u).eqTrans ((qmul_congr left right).eqTrans
    (scalar_body_at S V i j u).eqSymm)

private theorem compact_grid_dot (D P b d count H i j : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hi : Γ ⊢[PRAAx] lt i count)
    (hj : Γ ⊢[PRAAx] lt j (succ H)) :
    let A := evaluatedDiagram D (entry P i) b d (gridPoint j)
    let S := identityMatrix D P d count
    let R := retainedFillingCount D d
    let V := fillingGrid (increasingPolynomials D d) b d R H
    Γ ⊢[PRAAx] compactIdentityActionSum A d ≐ scalarDot S V R i j := by
  let A := evaluatedDiagram D (entry P i) b d (gridPoint j)
  let R := retainedFillingCount D d
  have hD := hv.shift; have hI := hi.shift; have hJ := hj.shift
  unfold compactIdentityActionSum scalarDot
  refine (sum_index_congr compactActionBody
    (retained_count_of_shape A D d (diagram_shape D (entry P i) b d (gridPoint j))) (.eqRefl _)).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift] at hD hI hJ ⊢
  exact sum_term_at _ _ _ _ _ _ _ _ (var 0) hD.wk hI.wk hJ.wk Prf.hyp0

private theorem grid_cell (D P b d count H i j : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] diagramRowValid D (entry P i) d)
    (hi : Γ ⊢[PRAAx] lt i count) (hj : Γ ⊢[PRAAx] lt j (succ H)) :
    let R := retainedFillingCount D d
    let V := fillingGrid (increasingPolynomials D d) b d R H
    let T := diagramPolynomials D P d count
    Γ ⊢[PRAAx] cell (rightMap (identityMatrix D P d count) V count R (succ H)) i j ≐
      cell (fillingGrid T b d count H) i j := by
  let P' := entry P i
  let z := gridPoint j
  let A := evaluatedDiagram D P' b d z
  let T := diagramPolynomials D P d count
  have data := row_labels_valid D P' d hv hp
  have poly := diagram_polynomial_at (Γ := Γ) D P d count i hi
  have value : Γ ⊢[PRAAx] fillingValue (entry T i) b d z ≐
      fillingValue (selectedLabelColumns (rowLabels D P' d) d) b d z := by
    ipra_congr (fillingValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [poly,.eqRefl b,.eqRefl d,.eqRefl z]
  have compact := (evaluated_labels_identity_expansion (rowLabels D P' d) b d z data).eqTrans
    (identity_action_compact A d)
  have row := (filling_grid_at T b d count H i j hi hj).eqTrans (value.eqTrans compact)
  exact (right_map_cell _ _ _ _ _ i j hi hj).eqTrans
    ((compact_grid_dot D P b d count H i j hv hi hj).eqSymm.eqTrans row.eqSymm)

/-- Every marked filling uses rows from the fixed diagram. -/
def markedRowsValid (D P d count : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift count) ⟶
    diagramRowValid (Syn.shift D) (entry (Syn.shift P) (var 0)) (Syn.shift d))

ipra_subst markedRowsValid [Syn.subst_shift,Syn.shift_subst,subst_diagramRowValid,subst_entry]

theorem marked_rows_at (D P d count i : PTm n) (h : Γ ⊢[PRAAx] markedRowsValid D P d count)
    (hi : Γ ⊢[PRAAx] lt i count) : Γ ⊢[PRAAx] diagramRowValid D (entry P i) d :=
  .impE (by simpa using h.allE i) hi

/-- Cauchy–Binet gives the reverse matrix identity on the literal common interpolation grid. -/
theorem diagram_grid_expansion (D P b d count : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] markedRowsValid D P d count) :
    Γ ⊢[PRAAx] gridExpansion (identityMatrix D P d count) (increasingPolynomials D d)
      (diagramPolynomials D P d count) b d (retainedFillingCount D d) count := by
  have hD := hv.shift.shift; have hP := hp.shift.shift
  let H := commonHorizon (increasingPolynomials D d) (diagramPolynomials D P d count)
    b d (retainedFillingCount D d) count
  unfold gridExpansion coefficientAgreement equalRow
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift] at hD hP ⊢
  exact recode_congr (grid_cell _ _ _ _ _ _ _ (var 0) hD.wk.wk
    (marked_rows_at _ _ _ _ _ hP.wk.wk Prf.hyp1) Prf.hyp1 Prf.hyp0)

theorem diagram_grid_expansion_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    ((fillingValid (var 0) (var 3) ⋏ markedRowsValid (var 0) (var 1) (var 3) (var 4)) ⟶
      gridExpansion (identityMatrix (var 0) (var 1) (var 3) (var 4))
        (increasingPolynomials (var 0) (var 3))
        (diagramPolynomials (var 0) (var 1) (var 3) (var 4))
        (var 2) (var 3) (retainedFillingCount (var 0) (var 3)) (var 4)) :=
  closeUniv 5 (.impI (diagram_grid_expansion _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

/-- The full generated value table is literally the marked filling grid, with its original rows
and the same ordered grid points. -/
theorem diagram_value_grid_eq (D P b d count H : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] markedRowsValid D P d count) :
    let R := retainedFillingCount D d
    Γ ⊢[PRAAx] valueRows (identityMatrix D P d count)
      (fillingGrid (increasingPolynomials D d) b d R H) count R (succ H) ≐
      fillingGrid (diagramPolynomials D P d count) b d count H := by
  intro R
  let A := identityMatrix D P d count
  let V := fillingGrid (increasingPolynomials D d) b d R H
  let G := diagramPolynomials D P d count
  change Γ ⊢[PRAAx] rightMap A V count R (succ H) ≐ fillingGrid G b d count H
  unfold rightMap fillingGrid table
  refine generated_sequence_eq _ _ count _ _ (.allI (.impI ?_))
  simp [Syn.shift]
  let Δ := lt (var 0) (Syn.shift count) :: Γ.map Fm.shift
  have left := right_map_row_at (Γ := Δ) (Syn.shift A) (Syn.shift V) (Syn.shift count) (Syn.shift R) (succ (Syn.shift H)) (var 0) Prf.hyp0
  have right : Δ ⊢[PRAAx] entry (fillingGrid (Syn.shift G) (Syn.shift b) (Syn.shift d) (Syn.shift count) (Syn.shift H)) (var 0) ≐ _ :=
    table_row _ _ _ _ (var 0) Prf.hyp0
  refine left.eqTrans (Prf.eqTrans ?_ right.eqSymm)
  unfold rowCombination row
  refine generated_sequence_eq _ _ (succ (Syn.shift H)) _ _ (.allI (.impI ?_))
  have hV := hv.shift.shift; have hP := hp.shift.shift
  have l := entry_congr left.shift (.eqRefl (var 0))
  have q := entry_congr right.shift (.eqRefl (var 0))
  simp [Fm.shift, Syn.shift, rowCombination, row, A, V, G, R, Δ] at hV hP l q ⊢
  exact l.wk.eqSymm.eqTrans ((grid_cell _ _ _ _ _ _ _ (var 0) hV.wk.wk
    (marked_rows_at _ _ _ _ _ hP.wk.wk Prf.hyp1) Prf.hyp1 Prf.hyp0).eqTrans q.wk)

private def markedHorizon (D P b d count : PTm n) : PTm n :=
  commonHorizon (increasingPolynomials D d) (diagramPolynomials D P d count)
    b d (retainedFillingCount D d) count

private def markedCoefficients (D P b d count : PTm n) : PTm n :=
  coefficientTable (diagramPolynomials D P d count) b d count (markedHorizon D P b d count)

def markedFullRank (D P b d count : PTm n) : Fm PTm n :=
  let L := succ (markedHorizon D P b d count)
  rank (transpose (markedCoefficients D P b d count) count L) L count ≐ count

/-- Transport the rank of the original marked value matrix to the computed filling coordinates. -/
def valueRankIdentity (D P b d count X k : PTm n) : Fm PTm n :=
  let R := retainedFillingCount D d
  let H := markedHorizon D P b d count
  let M := coefficientTable (increasingPolynomials D d) b d R H
  let C := fillingCoordinates M (markedCoefficients D P b d count) R count (succ H)
  rank (valueRows C X R count k) R k ≐ rank X count k

/-- The actual marked rows give the value-rank identity once their coefficient matrix has full rank. -/
theorem diagram_value_rows_rank (D P b d count X k : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] markedRowsValid D P d count)
    (hr : Γ ⊢[PRAAx] markedFullRank D P b d count) (hx : Γ ⊢[PRAAx] shape X count k) :
    Γ ⊢[PRAAx] valueRankIdentity D P b d count X k := by
  let S := identityMatrix D P d count
  let F := increasingPolynomials D d
  let B := diagramPolynomials D P d count
  let R := retainedFillingCount D d
  have grid := diagram_grid_expansion D P b d count hv hp
  have coefficients := coefficient_reverse_of_grid S F B b d R count grid
  exact value_rows_rank _ S X R count k hx (coefficient_split S _ _ R count _ hr coefficients)

/-- The computed grid and coefficient actions preserve the marked value rank in object iPRA. -/
theorem diagram_value_rows_rank_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    ((fillingValid (var 0) (var 3) ⋏ markedRowsValid (var 0) (var 1) (var 3) (var 4)) ⟶
      markedFullRank (var 0) (var 1) (var 2) (var 3) (var 4) ⟶ shape (var 5) (var 4) (var 6) ⟶
      valueRankIdentity (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) :=
  closeUniv 7 (.impI (.impI (.impI (diagram_value_rows_rank _ _ _ _ _ _ _
    Prf.hyp1.wk.andE₁ Prf.hyp1.wk.andE₂ Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramGrid
