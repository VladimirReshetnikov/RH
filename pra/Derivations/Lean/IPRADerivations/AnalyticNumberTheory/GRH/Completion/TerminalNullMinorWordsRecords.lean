import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsMinor

/-! Compile the site matrices and the row records into a list of
square actions using prefix selections on both sides. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gathered (X m s V : PTm n) :=
  rowSelectionTable (entry X s) (fstT V) (sndT V) m
ipra_subst gathered

def record (X Y m s V : PTm n) :=
  let I := initialRows (sndT V)
  TerminalFillingProductAction.columnData (gathered X m s V) (entry Y s) I I m (sndT V)
ipra_subst record [TerminalFillingProductAction.subst_columnData]

def recordsBody : PTm 2 :=
  let p := fstT (var 1)
  let q := sndT (var 1)
  record (fstT p) (sndT p) (fstT q)
    (entry (fstT (sndT q)) (var 0)) (entry (sndT (sndT q)) (var 0))

def records (X Y m S V r : PTm n) :=
  sequence recordsBody r (pairT (pairT X Y) (pairT m (pairT S V)))
ipra_subst records

theorem record_at (X Y m S V r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (records X Y m S V r) j ≐ record X Y m (entry S j) (entry V j) := by
  let p := pairT X Y
  let q := pairT m (pairT S V)
  refine (sequence_decode recordsBody (x := pairT p q) hj).eqTrans ?_
  simp only [recordsBody,inst2,subst_record,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) p q
  have b := snd_pair (Γ := Γ) p q
  ipra_congr (record (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [a.fstE,a.sndE,b.fstE,entry_congr b.sndE.fstE (.eqRefl j),
      entry_congr b.sndE.sndE (.eqRefl j)] using [subst_record]

theorem shape_at (X Y m S V r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] sndT (entry (records X Y m S V r) j) ≐ pairT m (sndT (entry V j)) :=
  (congrSnd (record_at _ _ _ _ _ _ _ hj)).eqTrans (snd_pair _ _)

theorem field_at (X Y m S V r j : PTm n) (k : Fin 4) (hj : Γ ⊢[PRAAx] lt j r) :
    let v := entry V j
    let s := entry S j
    let I := initialRows (sndT v)
    Γ ⊢[PRAAx] scalarFields (fstT (entry (records X Y m S V r) j)) k ≐
      ![gathered X m s v,entry Y s,I,I] k := by
  intro v s I
  have e := (congrFst (record_at X Y m S V r j hj)).eqTrans
    (fst_pair (scalarData (gathered X m s v) (entry Y s) I I) (pairT m (sndT v)))
  refine Prf.eqTrans ?_ (scalar_fields_at (gathered X m s v) (entry Y s) I I k)
  ipra_congr (scalarFields (var 0) k : PTm 1) with [e] using [subst_scalarFields]

#print axioms record_at
#print axioms shape_at
#print axioms field_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
