import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMarkingBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawFibreMarking
import IPRADerivations.Foundations.RealizerComposition

/-!
# Code bounds for the witnesses of the marking search, with open inputs

The marking search and the inner certificate search scan codes below bounds computed from the
diagram. `TerminalFillingMarkingBounds` and `TerminalSignedTableReading` prove that the witnesses
fit below these bounds for numerals, by reading the standard model. This module proves the
corresponding statements as object derivations with arbitrary terms:

* `sequence_le_cap`: a sequence code is at most the constant sequence of a cap, for any length at
  least its own, when every entry is at most the cap;
* `table_lt_signed_bound`: a rectangular table whose cells are at most `pairT cap cap` has a code
  below `signedTableSearchBound`, the bound used for the inverse and expansion witnesses;
* `raw_marking_code_bound`: the raw-order marking `rawFibreMarking D U F d` of any family `F` is
  below `markingCodeBound D d` as soon as the number of its members is at most
  `markingCountBound D d`.

The last statement has the count inequality as its only hypothesis. It does not prove that
inequality.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionBounds

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_row row row_lookup)
open LeanProofs.IPRA.Foundations.LeastBoundedWitness (mu_le)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode stack stack_succ)
open LeanProofs.IPRA.Foundations.RealizerComposition (sequence_mono)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open TerminalDiagramRadix (first_projection_le second_projection_le entry_le_code)
open TerminalFillingMarkingBounds (markingCountBound markingCodeBound)
open TerminalFillingProductAction (dimension height)
open TerminalSignedTableReading (signedTableSearchBound)
open TerminalSourceRawFibreMarking
  (fibreOrdinal fibreColumnMarking fibre_column_marking_at rawWordMarking raw_word_marking_at
    rawFibreMarking raw_fibre_marking_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem constant_stack_succ (x N : PTm n) :
    Γ ⊢[PRAAx] stack (var 1) (succ N) x ≐ pairT x (stack (var 1) N x) := by
  simpa only [inst2, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
    stack_succ (Γ := Γ) (var 1) N x

/-- Adding repetitions to a constant stack does not decrease its code. -/
theorem constant_stack_le_add (x N k : PTm n) :
    Γ ⊢[PRAAx] le (stack (var 1) N x) (stack (var 1) (N + k) x) := by
  ipra_qfind_at k with (le (stack (var 1) (Syn.shift N) (Syn.shift x))
      (stack (var 1) (Syn.shift N + var 0) (Syn.shift x))) (le_QF _ _) [subst_le, subst_ap2]
  · exact le_congr (.eqRefl _) (congrAp2 _ (add_zero N).eqSymm (.eqRefl x)) (le_refl _)
  · ipra_step [ih]
    exact le_trans ih (le_congr (snd_pair _ _)
      ((congrAp2 _ (add_succ _ _) (.eqRefl _)).eqTrans (constant_stack_succ _ _)).eqSymm
      (second_projection_le _))

/-- A constant sequence does not decrease when its length grows. -/
theorem constant_sequence_le (x N M : PTm n) (h : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le (sequence (var 1) N x) (sequence (var 1) M x) :=
  pairT_mono h (le_congr (.eqRefl _) (congrAp2 _ (eq_add_of_le h).eqSymm (.eqRefl x))
    (constant_stack_le_add x N (monus M N)))

/-- A sequence code is at most the constant sequence of a cap on its entries, at any length that
is at least its own. The entry hypothesis is a derivation under the index binder. -/
theorem sequence_le_cap (f : PTm 2) (N x M cap : PTm n) (hN : Γ ⊢[PRAAx] le N M)
    (h : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx]
      le (entry (sequence f (Syn.shift N) (Syn.shift x)) (var 0)) (Syn.shift cap)) :
    Γ ⊢[PRAAx] le (sequence f N x) (sequence (var 1) M cap) := by
  refine le_trans (sequence_mono f (var 1) N x cap (.allI (.impI ?_))) (constant_sequence_le cap N M hN)
  have decode := sequence_decode f (N := Syn.shift N) (x := Syn.shift x)
    (Prf.hyp0 : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift N))
  simpa only [inst2, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
    le_congr decode (.eqRefl _) h

/-- A table row is at most the constant sequence of a cap on its cells. The cell hypothesis is a
derivation under the column binder, about the cell program at the shifted row index. -/
theorem row_le_cap (body : PTm 3) (N x r cap : PTm n)
    (h : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx]
      le (Syn.subst ![Syn.shift r, var 0, Syn.shift x] body) (Syn.shift cap)) :
    Γ ⊢[PRAAx] le (row body N x r) (sequence (var 1) N cap) := by
  refine sequence_le_cap _ N (pairT r x) N cap (le_refl N) ?_
  have hj : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have read := row_lookup body (Syn.shift N) (Syn.shift x) (Syn.shift r) (var 0) hj
  simpa only [row, Syn.shift, subst_sequence, subst_pairT] using le_congr read.eqSymm (.eqRefl _) h

/-- A rectangular table whose cells are all at most `pairT cap cap` has a code below the bound
that the certificate search uses for a signed witness table of the same shape. The cell hypothesis
is a derivation under the row binder (`var 1`) and the column binder (`var 0`), about the cell
program `body` at these indices. -/
theorem table_lt_signed_bound (body : PTm 3) (R N x cap : PTm n)
    (h : lt (var 0) (Syn.shift (Syn.shift N)) :: (lt (var 0) (Syn.shift R) :: Γ.map Fm.shift).map Fm.shift
      ⊢[PRAAx] le (Syn.subst ![var 1, var 0, Syn.shift (Syn.shift x)] body)
        (Syn.shift (Syn.shift (pairT cap cap)))) :
    Γ ⊢[PRAAx] lt (table body R N x) (signedTableSearchBound R N cap) := by
  refine Order.lt_succ_of_le (sequence_le_cap _ R (pairT N x) R _ (le_refl R) ?_)
  have hr : lt (var 0) (Syn.shift R) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift R) := Prf.hyp0
  have rowEq := table_row body (Syn.shift R) (Syn.shift N) (Syn.shift x) (var 0) hr
  have bound := row_le_cap (Γ := lt (var 0) (Syn.shift R) :: Γ.map Fm.shift) body (Syn.shift N)
    (Syn.shift x) (var 0) (Syn.shift (pairT cap cap))
    (by simpa only [Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using h)
  simpa only [table, Syn.shift, subst_sequence, subst_pairT] using le_congr rowEq.eqSymm (.eqRefl _) bound

private theorem diagram_height_le (D j : PTm n) : Γ ⊢[PRAAx] le (height (entry D j)) D :=
  le_trans (second_projection_le (sndT (entry D j)))
    (le_trans (second_projection_le (entry D j)) (entry_le_code D j))

private theorem diagram_dimension_le (D j : PTm n) : Γ ⊢[PRAAx] le (dimension (entry D j)) D :=
  le_trans (first_projection_le (sndT (entry D j)))
    (le_trans (second_projection_le (entry D j)) (entry_le_code D j))

/-- The selector word of one column is bounded by the constant word of the diagram code, when the
column's height and dimension are at most that code. -/
theorem fibre_column_marking_le (U R b h D : PTm n) (hb : Γ ⊢[PRAAx] le b D) (hh : Γ ⊢[PRAAx] le h D) :
    Γ ⊢[PRAAx] le (fibreColumnMarking U R b h) (sequence (var 1) D D) := by
  refine sequence_le_cap _ h (pairT U (pairT b R)) D D hh ?_
  have ha : lt (var 0) (Syn.shift h) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift h) := Prf.hyp0
  have read := fibre_column_marking_at (Syn.shift U) (Syn.shift R) (Syn.shift b) (Syn.shift h) (var 0) ha
  have small : lt (var 0) (Syn.shift h) :: Γ.map Fm.shift ⊢[PRAAx]
      le (fibreOrdinal (Syn.shift U) (Syn.shift b) (entry (Syn.shift R) (var 0))) (Syn.shift D) :=
    le_trans (mu_le _ _) (Order.shift_le hb).wk
  simpa only [fibreColumnMarking, Syn.shift, subst_sequence, subst_pairT] using
    le_congr read.eqSymm (.eqRefl _) small

/-- The marking of one emitted word is bounded by the constant filling code of the diagram. -/
theorem raw_word_marking_le (D U R d : PTm n) :
    Γ ⊢[PRAAx] le (rawWordMarking D U R d) (sequence (var 1) d (sequence (var 1) D D)) := by
  refine sequence_le_cap _ d (pairT D (pairT U R)) d _ (le_refl d) ?_
  have hj : lt (var 0) (Syn.shift d) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift d) := Prf.hyp0
  have read := raw_word_marking_at (Syn.shift D) (Syn.shift U) (Syn.shift R) (Syn.shift d) (var 0) hj
  have small := fibre_column_marking_le (Γ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift)
    (entry (Syn.shift U) (var 0)) (entry (Syn.shift R) (var 0))
    (dimension (entry (Syn.shift D) (var 0))) (height (entry (Syn.shift D) (var 0))) (Syn.shift D)
    (diagram_dimension_le _ _) (diagram_height_le _ _)
  simpa only [rawWordMarking, Syn.shift, subst_sequence, subst_pairT] using
    le_congr read.eqSymm (.eqRefl _) small

/-- The raw-order marking of a family is below the code bound of the original marking search,
provided the family has at most `markingCountBound D d` members. -/
theorem raw_marking_code_bound (D U F d : PTm n)
    (hcount : Γ ⊢[PRAAx] le (length F) (markingCountBound D d)) :
    Γ ⊢[PRAAx] lt (rawFibreMarking D U F d) (markingCodeBound D d) := by
  refine Order.lt_succ_of_le (sequence_le_cap _ (length F) (pairT D (pairT U (pairT F d)))
    (markingCountBound D d) (sequence (var 1) d (sequence (var 1) D D)) hcount ?_)
  have hi : lt (var 0) (Syn.shift (length F)) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (length (Syn.shift F)) := by
    simpa only [Syn.shift, subst_length] using
      (Prf.hyp0 : lt (var 0) (Syn.shift (length F)) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift (length F)))
  have read := raw_fibre_marking_at (Syn.shift D) (Syn.shift U) (Syn.shift F) (Syn.shift d) (var 0) hi
  have small := raw_word_marking_le (Γ := lt (var 0) (Syn.shift (length F)) :: Γ.map Fm.shift)
    (Syn.shift D) (Syn.shift U) (entry (Syn.shift F) (var 0)) (Syn.shift d)
  simpa only [rawFibreMarking, Syn.shift, subst_sequence, subst_pairT, subst_length] using
    le_congr read.eqSymm (.eqRefl _) small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionBounds
