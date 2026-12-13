import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsRows

/-! Index a rectangular site matrix by the triple of site, row and
source column. Read it at an arbitrary common Gaussian assignment. -/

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
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open TerminalFillingMinorAction (selection_in_at)
open TerminalFillingKronecker (labelRange subst_labelRange)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange
  columnLabelRange columnLabelRangeAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def address (N m s b k : PTm n) := (s*N+b)*m+k
ipra_subst address

def volume (Q N m : PTm n) := Q*N*m
ipra_subst volume

theorem address_lt (Q N m s b k : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hb : Γ ⊢[PRAAx] lt b N) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] lt (address N m s b k) (volume Q N m) :=
  Order.mul_add_lt_mul (Order.mul_add_lt_mul hs hb) hk

def gridBody : PTm 3 :=
  let s := fstT (var 2)
  let t := sndT (var 2)
  address (fstT t) (sndT t) s (var 0) (var 1)

def grid (N m s : PTm n) := table gridBody N m (pairT s (pairT N m))
ipra_subst grid

theorem grid_at (N m s b k : PTm n) (hb : Γ ⊢[PRAAx] lt b N)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (grid N m s) b k ≐ address N m s b k := by
  refine (table_lookup gridBody _ _ _ _ _ hb hk).eqTrans ?_
  simp only [gridBody,subst_address,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have e := snd_pair (Γ := Γ) s (pairT N m)
  ipra_congr (address (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [e.fstE,e.sndE,fst_pair s (pairT N m),.eqRefl b,.eqRefl k] using [subst_address]

def sitesBody : PTm 2 :=
  let a := sndT (var 1)
  let N := fstT a
  let m := sndT a
  table evaluationBody N m (pairT (fstT (var 1)) (grid N m (var 0)))

def sites (x Q N m : PTm n) := sequence sitesBody Q (pairT x (pairT N m))
ipra_subst sites

theorem sites_at (x Q N m s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (sites x Q N m) s ≐ table evaluationBody N m (pairT x (grid N m s)) := by
  refine (sequence_decode sitesBody hs).eqTrans ?_
  simp only [sitesBody,inst2,subst_table,subst_grid,subst_pairT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have e := snd_pair (Γ := Γ) x (pairT N m)
  ipra_congr (table evaluationBody (var 0) (var 1)
    (pairT (var 2) (grid (var 0) (var 1) (var 3))) : PTm 4)
    with [e.fstE,e.sndE,fst_pair x (pairT N m),.eqRefl s] using [subst_table,subst_grid]

theorem sites_cell (x Q N m s b k : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hb : Γ ⊢[PRAAx] lt b N) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (entry (sites x Q N m) s) b k ≐ entry x (address N m s b k) := by
  refine (entry_congr (entry_congr (sites_at _ _ _ _ _ hs) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (table_lookup evaluationBody N m (pairT x (grid N m s)) _ _ hb hk).eqTrans ?_
  simp only [evaluationBody,subst_entry,subst_fstT,subst_sndT,subst_cell,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  exact entry_congr (fst_pair _ _) ((entry_congr (entry_congr (snd_pair _ _)
    (.eqRefl _)) (.eqRefl _)).eqTrans (grid_at N m s b k hb hk))

#print axioms address_lt
#print axioms grid_at
#print axioms sites_at
#print axioms sites_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
