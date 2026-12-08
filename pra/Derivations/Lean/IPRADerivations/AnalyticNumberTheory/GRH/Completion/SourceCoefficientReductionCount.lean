import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionInvariant
import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Core.Pigeonhole

/-!
# The count bound of the marking search for the computed family

`family_count_bound`: under the validity predicate of the source inputs, the family of a cell has
fewer members than `markingCountBound D d`, the count bound of the original marking search. The
inputs are arbitrary terms in an arbitrary context.

Each row of the raw-order marking is packed into one number below
`((D + 1) ^ D) ^ d`: column `j` contributes the digits of its live positions in radix `D + 1`, and
the columns are the digits in radix `(D + 1) ^ D` (`wordCode`). Two rows with the same code have
the same local ordinals at every live slot, hence, through the fibre table, the two family members
have the same global rows at every live slot. By `family_members_distinct` this does not happen at
two different positions, so the pigeonhole principle bounds the number of members by the number of
codes.

`search_result_of_raw_inverse_expansion` uses the bound: under the validity predicate, bounded
existence of the two certificate codes for the raw marking is the only remaining hypothesis for the
original search result.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionCount

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dm)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.Permutation (rangeAll)
open LeanProofs.IPRA.Pigeonhole (pigeonhole phpI phpJ)
open SourceCoefficientReductionDiffer (wordsDiffer differColumn differSlot words_differ_elim)
open SourceCoefficientReductionInvariant (sourceInputsValid search_result_of_raw_certificate)
open SourceCoefficientReductionSearch (searchResult)
open SourceCoefficientReductionSeparation (family_members_distinct)
open TerminalBorderingColumns (columnCount input_column_count input_height_at)
open TerminalDiagramRadix (diagramRadix first_projection_le second_projection_le entry_le_code)
open TerminalFillingMarkingBounds (markingCountBound)
open TerminalFillingProductAction (dimension height subst_height)
open TerminalFillingSearchProgram (diagramInverseSearchBound diagramExpansionSearchBound)
open TerminalIntegralCertificateSearch (boundedCertificate)
open TerminalSourceColourCoverage (raw_fibre_coverage_of_complete)
open TerminalSourceFamilyTable (profile familyAt tableSize columns)
open TerminalSourceRawBranchLayout (table_diagram_shape_at)
open TerminalSourceRawFibreCoverage (raw_fibre_coverage_at)
open TerminalSourceRawFibreMarking (rawFibreMarking raw_fibre_marking_slot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The digit of one slot -/

/-- The entry of the row word `R` at position `a` if the position is below the height `h`, and
zero otherwise, reduced below `D + 1`. -/
def slotDigit (R h D a : PTm n) : PTm n := rem (sg (monus h a) * entry R a) (succ D)

ipra_subst slotDigit [sg, subst_ap1, PTm.subst_monus, subst_entry, ConciseIPRA.PTm.subst_succ]

theorem slot_digit_lt (R h D a : PTm n) : Γ ⊢[PRAAx] lt (slotDigit R h D a) (succ D) :=
  (dm (Common.succ_pos D) _).andE₂

/-- At a live position with an entry at most `D`, the digit is the entry. -/
theorem slot_digit_live (R h D a : PTm n) (ha : Γ ⊢[PRAAx] lt a h)
    (he : Γ ⊢[PRAAx] le (entry R a) D) : Γ ⊢[PRAAx] slotDigit R h D a ≐ entry R a := by
  have on : Γ ⊢[PRAAx] sg (monus h a) ≐ one :=
    sg_of_ne (.impI (le_lt_absurd _ (Prf.hyp0 : _ ⊢[PRAAx] le h a) ha.wk))
  have value : Γ ⊢[PRAAx] sg (monus h a) * entry R a ≐ entry R a :=
    (congrMul on (.eqRefl _)).eqTrans (one_mul _)
  have reduced : Γ ⊢[PRAAx] slotDigit R h D a ≐ rem (entry R a) (succ D) := by
    unfold slotDigit
    ipra_congr (rem (var 0) (var 1) : PTm 2) with [value, .eqRefl (succ D)]
  exact reduced.eqTrans (rem_of_lt (Common.succ_pos D) (Order.lt_succ_of_le he))

/-! ## The code of one column -/

private def rowDigitBody : PTm 2 :=
  slotDigit (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem row_digit_at (R h D a : PTm n) :
    Γ ⊢[PRAAx] inst2 rowDigitBody a (pairT R (pairT h D)) ≐ slotDigit R h D a := by
  simp only [rowDigitBody, inst2, subst_slotDigit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) R (pairT h D)
  ipra_congr (slotDigit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair R (pairT h D), tail.fstE, tail.sndE, .eqRefl a] using [subst_slotDigit]

/-- The digits of the first `D` positions of a column, packed in radix `D + 1`. -/
def columnCode (R h D : PTm n) : PTm n := packed rowDigitBody D (pairT R (pairT h D)) (succ D)

ipra_subst columnCode [subst_packed, subst_pairT, ConciseIPRA.PTm.subst_succ]

private theorem row_digits_bounded (R h D : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      lt (inst2 rowDigitBody (var 0) (Syn.shift (pairT R (pairT h D)))) (Syn.shift (succ D))) := by
  refine .allI (.impI ?_)
  rw [shift_pairT, shift_pairT]
  have small := slot_digit_lt (Γ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift)
    (Syn.shift R) (Syn.shift h) (Syn.shift D) (var 0)
  simpa only [Syn.shift, ConciseIPRA.PTm.subst_succ] using
    lt_congr (row_digit_at _ _ _ _).eqSymm (.eqRefl _) small

theorem column_code_lt (R h D : PTm n) : Γ ⊢[PRAAx] lt (columnCode R h D) (pw (succ D) D) :=
  packed_lt rowDigitBody D _ (succ D) (row_digits_bounded R h D)

theorem column_code_digit (R h D a : PTm n) (ha : Γ ⊢[PRAAx] lt a D) :
    Γ ⊢[PRAAx] rem (quo (columnCode R h D) (pw (succ D) a)) (succ D) ≐ slotDigit R h D a :=
  (packed_digit rowDigitBody D _ (succ D) a (row_digits_bounded R h D) ha).eqTrans (row_digit_at R h D a)

/-! ## The code of one marked row -/

private def colDigitBody : PTm 2 :=
  columnCode (entry (sndT (var 1)) (var 0)) (height (entry (fstT (var 1)) (var 0))) (fstT (var 1))

private theorem col_digit_at (D W j : PTm n) :
    Γ ⊢[PRAAx] inst2 colDigitBody j (pairT D W) ≐ columnCode (entry W j) (height (entry D j)) D := by
  simp only [colDigitBody, inst2, subst_columnCode, subst_entry, subst_height, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (columnCode (entry (var 1) (var 2)) (height (entry (var 0) (var 2))) (var 0) : PTm 3)
    with [fst_pair D W, snd_pair D W, .eqRefl j] using [subst_columnCode, subst_height, subst_entry]

/-- The column codes of the first `d` columns of a marked row, packed in radix `(D + 1) ^ D`. -/
def wordCode (D d W : PTm n) : PTm n := packed colDigitBody d (pairT D W) (pw (succ D) D)

ipra_subst wordCode [subst_packed, subst_pairT, pw, subst_ap2, ConciseIPRA.PTm.subst_succ]

private theorem col_digits_bounded (D d W : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      lt (inst2 colDigitBody (var 0) (Syn.shift (pairT D W))) (Syn.shift (pw (succ D) D))) := by
  refine .allI (.impI ?_)
  rw [shift_pairT]
  have small := column_code_lt (Γ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift)
    (entry (Syn.shift W) (var 0)) (height (entry (Syn.shift D) (var 0))) (Syn.shift D)
  simpa only [Syn.shift, pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using
    lt_congr (col_digit_at _ _ _).eqSymm (.eqRefl _) small

/-- Every marked row, of any shape, has a code below the number of codes. -/
theorem word_code_lt (D d W : PTm n) : Γ ⊢[PRAAx] lt (wordCode D d W) (pw (pw (succ D) D) d) :=
  packed_lt colDigitBody d _ _ (col_digits_bounded D d W)

theorem word_code_digit (D d W j : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rem (quo (wordCode D d W) (pw (pw (succ D) D) j)) (pw (succ D) D) ≐
      columnCode (entry W j) (height (entry D j)) D :=
  (packed_digit colDigitBody d _ _ j (col_digits_bounded D d W) hj).eqTrans (col_digit_at D W j)

private theorem diagram_height_le (D j : PTm n) : Γ ⊢[PRAAx] le (height (entry D j)) D :=
  le_trans (second_projection_le (sndT (entry D j)))
    (le_trans (second_projection_le (entry D j)) (entry_le_code D j))

private theorem diagram_dimension_le (D j : PTm n) : Γ ⊢[PRAAx] le (dimension (entry D j)) D :=
  le_trans (first_projection_le (sndT (entry D j)))
    (le_trans (second_projection_le (entry D j)) (entry_le_code D j))

/-- Two marked rows with the same code have the same entry at every live slot whose entries are at
most `D`. -/
theorem slot_of_code_eq (D d W W' j a : PTm n)
    (same : Γ ⊢[PRAAx] wordCode D d W ≐ wordCode D d W')
    (hj : Γ ⊢[PRAAx] lt j d) (ha : Γ ⊢[PRAAx] lt a (height (entry D j)))
    (he : Γ ⊢[PRAAx] le (entry (entry W j) a) D) (he' : Γ ⊢[PRAAx] le (entry (entry W' j) a) D) :
    Γ ⊢[PRAAx] entry (entry W j) a ≐ entry (entry W' j) a := by
  let h := height (entry D j)
  have aD : Γ ⊢[PRAAx] lt a D := lt_of_lt_of_le ha (diagram_height_le D j)
  have outer : Γ ⊢[PRAAx] rem (quo (wordCode D d W) (pw (pw (succ D) D) j)) (pw (succ D) D) ≐
      rem (quo (wordCode D d W') (pw (pw (succ D) D) j)) (pw (succ D) D) := by
    ipra_congr (rem (quo (var 0) (var 1)) (var 2) : PTm 3) with [same, .eqRefl _, .eqRefl _]
  have col : Γ ⊢[PRAAx] columnCode (entry W j) h D ≐ columnCode (entry W' j) h D :=
    (word_code_digit D d W j hj).eqSymm.eqTrans (outer.eqTrans (word_code_digit D d W' j hj))
  have inner : Γ ⊢[PRAAx] rem (quo (columnCode (entry W j) h D) (pw (succ D) a)) (succ D) ≐
      rem (quo (columnCode (entry W' j) h D) (pw (succ D) a)) (succ D) := by
    ipra_congr (rem (quo (var 0) (var 1)) (var 2) : PTm 3) with [col, .eqRefl _, .eqRefl _]
  have digit : Γ ⊢[PRAAx] slotDigit (entry W j) h D a ≐ slotDigit (entry W' j) h D a :=
    (column_code_digit _ h D a aD).eqSymm.eqTrans (inner.eqTrans (column_code_digit _ h D a aD))
  exact (slot_digit_live _ h D a ha he).eqSymm.eqTrans (digit.eqTrans (slot_digit_live _ h D a ha he'))

/-! ## Two members of the family have different codes -/

private theorem no_collision (D U S r c q i j : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (length (familyAt S q c))) :
    Γ ⊢[PRAAx] neg
      (wordCode D (columnCount (profile S r c))
          (entry (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c))) i) ≐
        wordCode D (columnCount (profile S r c))
          (entry (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c))) j)) := by
  let p := profile S r c
  let d := columnCount p
  let F := familyAt S q c
  let P := rawFibreMarking D U F d
  have hc := valid.andE₁
  have shape := valid.andE₂.andE₂.andE₁
  have cover := raw_fibre_coverage_of_complete D U S r c q shape valid.andE₂.andE₂.andE₂.andE₁ hc
  have hi : Γ ⊢[PRAAx] lt i (length F) := lt_of_lt_of_le hij (le_of_lt hj)
  have slot := words_differ_elim S c (entry F i) (entry F j) (family_members_distinct S q c i j hc hj hij)
  let jj := differColumn S c (entry F i) (entry F j)
  let aa := differSlot S c (entry F i) (entry F j)
  have jd : Γ ⊢[PRAAx] lt jj d := lt_congr (.eqRefl _) (input_column_count _ _ _ _ _).eqSymm slot.andE₁
  have heightEq := (table_diagram_shape_at D U p jj shape jd).andE₂.eqTrans (input_height_at _ _ _ _ _ _)
  have aH : Γ ⊢[PRAAx] lt aa (height (entry D jj)) := lt_congr (.eqRefl _) heightEq.eqSymm slot.andE₂.andE₁
  have mark := raw_fibre_marking_slot D U F d i jj aa hi jd aH (raw_fibre_coverage_at D U F d i jj aa cover hi jd aH)
  have mark' := raw_fibre_marking_slot D U F d j jj aa hj jd aH (raw_fibre_coverage_at D U F d j jj aa cover hj jd aH)
  refine .impI ?_
  have slots := slot_of_code_eq D d (entry P i) (entry P j) jj aa Prf.hyp0 jd.wk aH.wk
    (le_trans (le_of_lt mark.andE₁) (diagram_dimension_le D jj)).wk
    (le_trans (le_of_lt mark'.andE₁) (diagram_dimension_le D jj)).wk
  exact .impE slot.andE₂.andE₂.wk
    (mark.andE₂.wk.eqSymm.eqTrans ((entry_congr (.eqRefl _) slots).eqTrans mark'.andE₂.wk))

/-! ## The pigeonhole argument -/

private def codeBody : PTm 2 :=
  wordCode (fstT (var 1)) (fstT (sndT (var 1))) (entry (sndT (sndT (var 1))) (var 0))

private theorem code_body_at (D d P t : PTm n) :
    Γ ⊢[PRAAx] inst2 codeBody t (pairT D (pairT d P)) ≐ wordCode D d (entry P t) := by
  simp only [codeBody, inst2, subst_wordCode, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) D (pairT d P)
  ipra_congr (wordCode (var 0) (var 1) (entry (var 2) (var 3)) : PTm 4)
    with [fst_pair D (pairT d P), tail.fstE, tail.sndE, .eqRefl t] using [subst_wordCode, subst_entry]

private theorem code_range (D d P : PTm n) :
    Γ ⊢[PRAAx] rangeAll codeBody (pw (pw (succ D) D) d) (pairT D (pairT d P)) := by
  refine .allI ?_
  rw [shift_pairT, shift_pairT]
  have small := word_code_lt (Γ := Γ.map Fm.shift) (Syn.shift D) (Syn.shift d) (entry (Syn.shift P) (var 0))
  simpa only [Syn.shift, pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using
    lt_congr (code_body_at _ _ _ _).eqSymm (.eqRefl _) small

/-- Under the validity predicate of the source inputs, the family of the cell has fewer members
than the count bound of the original marking search. -/
theorem family_count_bound (D U S r c q : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] lt (length (familyAt S q c)) (markingCountBound D (columnCount (profile S r c))) := by
  let d := columnCount (profile S r c)
  let F := familyAt S q c
  let P := rawFibreMarking D U F d
  let K := pw (pw (succ D) D) d
  let x := pairT D (pairT d P)
  have php := pigeonhole (Γ := Γ) (S := codeBody) (K := K) (x := x) (code_range D d P)
  refine .orE (lt_or_le K (length F)) ?_ (Order.lt_succ_of_le Prf.hyp0)
  have hj : (lt K (length F)) :: Γ ⊢[PRAAx] lt (phpJ codeBody K x) (length F) :=
    lt_of_le_of_lt php.andE₂.andE₁.wk Prf.hyp0
  have codes : (lt K (length F)) :: Γ ⊢[PRAAx]
      wordCode D d (entry P (phpI codeBody K x)) ≐ wordCode D d (entry P (phpJ codeBody K x)) :=
    (code_body_at D d P _).eqSymm.eqTrans (php.andE₂.andE₂.wk.eqTrans (code_body_at D d P _))
  exact .botE _ (.impE (no_collision D U S r c q _ _ valid.wk php.andE₁.wk hj) codes)

/-- Under the validity predicate, bounded existence of the inverse and expansion codes for the
raw-order marking of the computed family gives the original search result. -/
theorem search_result_of_raw_inverse_expansion (D U S r c q : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (cert : Γ ⊢[PRAAx] boundedCertificate D
      (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c))
      (length (familyAt S q c))
      (diagramInverseSearchBound D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramExpansionSearchBound D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))) :
    Γ ⊢[PRAAx] searchResult D (columnCount (profile S r c)) :=
  search_result_of_raw_certificate D U S r c q valid ((family_count_bound D U S r c q valid).andI cert)

/-- The coefficient cap that enters the two certificate bounds is positive. -/
theorem coefficient_cap_pos (D P d count : PTm n) :
    Γ ⊢[PRAAx] lt zero (TerminalFillingCoefficientCap.diagramCoefficientCap D P d count) :=
  Order.lt_succ_of_le (zero_le _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionCount
