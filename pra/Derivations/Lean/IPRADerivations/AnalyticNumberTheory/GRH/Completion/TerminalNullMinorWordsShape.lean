import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsRecords

/-! Only the height at each column and the source dimension determine
the retained ordinals. The site data and both evaluations are immaterial. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalMatrixFiniteSums (scalarData scalarFields subst_scalarData subst_scalarFields scalar_fields_at)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at tupleData
  subst_tupleData subst_choiceData)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at selectionIn subst_selectionIn)
open TerminalFillingProductAction (columnData subst_columnData columnValid subst_columnValid fillingValid
  subst_fillingValid dimension subst_dimension height subst_height fillingProduct filling_action_mul
  fillingRadix subst_fillingRadix actionSummand leftFillingTerm rightFillingTerm separated_read
  retainedFillingCount subst_retainedFillingCount retainedFillingWord subst_retainedFillingWord
  compactActionData subst_compactActionData compact_right_minor_at compact_rows_in_range)
open TerminalRowMinor (rowSelectionTable subst_rowSelectionTable row_selection_at)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalar_body_at scalar_dot_canonical scalar_dot_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq recode_canonical)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalValueEquality (value_equal_of_code equal_values_of_recode_equal)
open TerminalFillingProductAction (sameColumnShape selection_transport filling_radix_of_shape
  retained_count_of_shape retained_word_of_shape)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fitsSource (m V r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    le (sndT (entry (Syn.shift V) (var 0))) (Syn.shift m))
ipra_subst fitsSource [Syn.subst_shift,Syn.shift_subst]

theorem fits_at (m V r j : PTm n) (h : Γ ⊢[PRAAx] fitsSource m V r)
    (hj : Γ ⊢[PRAAx] lt j r) : Γ ⊢[PRAAx] le (sndT (entry V j)) m := by
  ipra_elim h at j with [hj] using [fitsSource,subst_entry]

theorem valid_record (X Y m S V r j : PTm n) (h : Γ ⊢[PRAAx] fitsSource m V r)
    (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] columnValid (entry (records X Y m S V r) j) := by
  have e := shape_at X Y m S V r j hj
  have ok := initial_in _ _ (fits_at _ _ _ _ h hj)
  exact .andI (selection_transport (field_at X Y m S V r j 2 hj) e.sndE e.fstE ok)
    (selection_transport (field_at X Y m S V r j 3 hj) e.sndE e.fstE ok)

theorem valid_records (X Y m S V r : PTm n) (h : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] fillingValid (records X Y m S V r) r := by
  unfold fillingValid
  ipra_enter [hj] with [h] using [subst_fitsSource,subst_records]
  exact valid_record _ _ _ _ _ _ _ h hj

def shape (m V r : PTm n) := records zero zero m zero V r
ipra_subst shape

theorem records_shape (X Y m S V r : PTm n) :
    Γ ⊢[PRAAx] sameColumnShape (records X Y m S V r) (shape m V r) r := by
  unfold sameColumnShape shape
  ipra_enter [hj] using [subst_records]
  ipra_scope j sh Δ shifting [X,Y,m,S,V,r]
  have e := shape_at X' Y' m' S' V' r' j hj
  have f := shape_at zero zero m' zero V' r' j hj
  exact .andI (e.fstE.eqTrans f.fstE.eqSymm) (e.sndE.eqTrans f.sndE.eqSymm)

#print axioms fits_at
#print axioms valid_record
#print axioms valid_records
#print axioms records_shape

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
