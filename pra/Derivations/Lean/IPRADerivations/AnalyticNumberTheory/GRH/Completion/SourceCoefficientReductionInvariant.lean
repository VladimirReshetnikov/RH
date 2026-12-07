import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceColourCoverage

/-!
# The source-basis certificate for open inputs: statement, reduction and the empty case

The inputs are the ones used by the open-index layout and trace theorems of the source family
(`TerminalSourceRawBranchLayout`, `TerminalSourceRawCoefficientTrace`): a diagram code `D`, the table
`U` of its colour fibres, the packed shape `S`, a profile row `r`, a height ordinal `c` and a row
count `q`. The marking is the raw-order marking `rawFibreMarking D U (familyAt S q c) d` of the
family computed by the primitive recursive table, with `d = columnCount (profile S r c)`.

Proved here, for arbitrary terms in an arbitrary context:

* `search_result_of_raw_certificate`: under the bounded validity predicate `sourceInputsValid`,
  the formula `rawCertificate` (a count bound for the family and bounded existence of the two
  integral certificate codes for the raw marking) gives the original search result. The row
  validity of the marking and its code bound are derived, not assumed.
* `certificate_of_no_rows`, `search_result_of_no_fillings`, `search_result_of_tall_column`: the
  case in which the diagram has no increasing filling. The empty marking passes the certificate and
  the original search succeeds. A valid diagram with a column taller than its dimension is such a
  diagram (`no_fillings_of_tall_column`): for example a profile that asks a column for more rows
  than its colour fibre has.

Not proved here: that `rawCertificate` is derivable from `sourceInputsValid`. That producer is the
open part of the uniform theorem. It needs in particular that the computed family has no repeated
word (a marking with a repeated row has no right inverse), which the predicate does not yet state.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionInvariant

open_ipra
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells)
open SourceCoefficientReductionSearch (searchResult search_result_of_witness search_result_of_certificate)
open SourceCoefficientReductionBounds (raw_marking_code_bound)
open TerminalBorderingColumns (columnCount)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingMarkingBounds (markingCountBound markingCodeBound)
open TerminalFillingMinorAction (selection_in_at)
open TerminalFillingProductAction
  (fillingValid dimension height subst_dimension retainedFillingCount subst_retainedFillingCount
    retained_filling_column compact_rows_in_range)
open TerminalFillingSearchProgram (diagramInverseSearchBound diagramExpansionSearchBound)
open TerminalIntegralCertificateSearch (boundedCertificate)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit certificate_reflect)
open TerminalRowIncreasing (increasingRows increasing_at increasing_word_bit_reflection)
open TerminalSourceColourCoverage (sourceFibreComplete raw_fibre_coverage_of_complete)
open TerminalSourceFamilyTable
  (tableSize profile familyAt columns rowColours columnColours subst_columns subst_rowColours
    subst_columnColours)
open TerminalSourceRawBranchLayout (tableDiagramShape)
open TerminalSourceRawFibreCoverage (raw_fibre_marking_valid)
open TerminalSourceRawFibreMarking (rawFibreMarking)
open TerminalWeylCoefficientSplit (coefficientAgreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The validity predicate -/

/-- Every local ordinal of the fibre of column `j` names a global row below `q` whose colour is the
colour of the column. -/
def columnFibreSound (D U S q j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (dimension (entry D j))) ⟶
    (lt (entry (Syn.shift (entry U j)) (var 0)) (Syn.shift q) ⋏
      (entry (Syn.shift (rowColours S)) (entry (Syn.shift (entry U j)) (var 0)) ≐
        Syn.shift (entry (columnColours S) j))))

/-- The fibre table lists only rows of the matching colour among the first `q` rows. This is the
converse of `TerminalSourceColourCoverage.sourceFibreComplete`. -/
def sourceFibreSound (D U S q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (columns S)) ⟶
    columnFibreSound (Syn.shift D) (Syn.shift U) (Syn.shift S) (Syn.shift q) (var 0))

ipra_subst columnFibreSound [subst_up_shift', subst_lt, subst_entry, subst_rowColours, subst_columnColours,
  subst_dimension]
ipra_subst sourceFibreSound [subst_up_shift', subst_lt, subst_columns, subst_columnFibreSound]

/-- The bounded validity predicate for the source inputs: the height ordinal is in the table, the
diagram selections are in range, each diagram column carries the paired labels of its fibre and the
height of the profile, and the fibre table lists exactly the rows of the matching colour below `q`.
All quantifiers are bounded by terms. -/
def sourceInputsValid (D U S r c q : PTm n) : Fm PTm n :=
  lt c (tableSize S) ⋏ (fillingValid D (columnCount (profile S r c)) ⋏
    (tableDiagramShape D U (profile S r c) ⋏ (sourceFibreComplete D U S q ⋏ sourceFibreSound D U S q)))

/-! ## The certificate statement for the raw marking and its reduction to the search -/

/-- The family at height ordinal `c` and row count `q` has fewer members than the count bound of
the marking search, and its raw-order marking has integral inverse and expansion codes below the
bounds of the certificate search that pass the certificate of the original diagram. -/
def rawCertificate (D U S r c q : PTm n) : Fm PTm n :=
  let d := columnCount (profile S r c)
  let F := familyAt S q c
  let P := rawFibreMarking D U F d
  lt (length F) (markingCountBound D d) ⋏
    boundedCertificate D P (diagramRadix D d) d (length F)
      (diagramInverseSearchBound D P d (length F)) (diagramExpansionSearchBound D P d (length F))

/-- Under the validity predicate, the certificate statement for the raw marking gives the original
search result. The marking's row validity follows from fibre completeness and its code bound from
the count bound. -/
theorem search_result_of_raw_certificate (D U S r c q : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (cert : Γ ⊢[PRAAx] rawCertificate D U S r c q) :
    Γ ⊢[PRAAx] searchResult D (columnCount (profile S r c)) := by
  let d := columnCount (profile S r c)
  let F := familyAt S q c
  have cover := raw_fibre_coverage_of_complete D U S r c q valid.andE₂.andE₂.andE₁
    valid.andE₂.andE₂.andE₂.andE₁ valid.andE₁
  exact search_result_of_certificate D d (rawFibreMarking D U F d) (length F)
    (raw_marking_code_bound D U F d (le_of_lt cert.andE₁)) cert.andE₁
    (raw_fibre_marking_valid D U F d cover) cert.andE₂

/-! ## The case without increasing fillings -/

/-- If the diagram has no increasing filling and the marking has no row, every pair of codes passes
the certificate: both the identity and the expansion conditions are empty. -/
theorem certificate_of_no_rows (D P b d count U Z : PTm n)
    (hR : Γ ⊢[PRAAx] retainedFillingCount D d ≐ zero) (hc : Γ ⊢[PRAAx] count ≐ zero) :
    Γ ⊢[PRAAx] diagramCertificateBit D P b d count U Z ≐ one := by
  refine (certificate_reflect _ _ _ _ _ _ _).iffMpr (.andI ?_ ?_)
  · unfold identityCells
    ipra_enter [hi] with [hc]
    exact lt_zero_absurd _ (lt_congr (.eqRefl _) hc hi)
  · unfold coefficientAgreement
    ipra_enter [hi] with [hR] using [subst_retainedFillingCount]
    exact lt_zero_absurd _ (lt_congr (.eqRefl _) hR hi)

/-- A diagram without increasing fillings: the original marking search succeeds, with the empty
marking as a witness. No validity hypothesis is needed. -/
theorem search_result_of_no_fillings (D d : PTm n)
    (hR : Γ ⊢[PRAAx] retainedFillingCount D d ≐ zero) : Γ ⊢[PRAAx] searchResult D d := by
  have rows : Γ ⊢[PRAAx] markedRowsValid D zero d zero := by
    unfold markedRowsValid
    ipra_enter [hi]
    exact lt_zero_absurd _ hi
  exact search_result_of_witness D d zero zero zero zero (Order.lt_succ_of_le (zero_le _))
    (Order.lt_succ_of_le (zero_le _)) rows (Order.lt_succ_of_le (zero_le _))
    (Order.lt_succ_of_le (zero_le _)) (certificate_of_no_rows D zero _ d zero zero zero hR (.eqRefl _))

/-- A strictly increasing word is bounded below by its position. -/
theorem increasing_entry_ge (P N m : PTm n) (h : Γ ⊢[PRAAx] increasingRows P N)
    (hm : Γ ⊢[PRAAx] lt m N) : Γ ⊢[PRAAx] le m (entry P m) := by
  ipra_qfind_upto m with (le (var 0) (entry (Syn.shift P) (var 0))) (le_QF _ _) [subst_le, subst_entry]
  · exact zero_le _
  · ipra_step [ih, hlt] with [h, hm]
    exact lt_of_le_of_lt ih (increasing_at _ _ h (Order.lt_succ_of_le (le_refl _)) (lt_of_le_of_lt hlt hm))

private theorem tall_column_absurd (D d k : PTm n) (φ : Fm PTm n) (hv : Γ ⊢[PRAAx] fillingValid D d)
    (hk : Γ ⊢[PRAAx] lt k d)
    (tall : Γ ⊢[PRAAx] lt (dimension (entry D k)) (height (entry D k)))
    (hi : Γ ⊢[PRAAx] lt zero (retainedFillingCount D d)) : Γ ⊢[PRAAx] φ := by
  have col := retained_filling_column D d zero k hi hk
  have inc := (increasing_word_bit_reflection _ _ _).andE₁.impE col.andE₂
  have range := compact_rows_in_range D d zero k hv hk
  have lower := increasing_entry_ge _ _ _ inc tall
  exact lt_irrefl _ _ (lt_of_le_of_lt lower (selection_in_at range tall))

/-- A valid diagram with a column taller than its dimension has no increasing filling. -/
theorem no_fillings_of_tall_column (D d k : PTm n) (hv : Γ ⊢[PRAAx] fillingValid D d)
    (hk : Γ ⊢[PRAAx] lt k d)
    (tall : Γ ⊢[PRAAx] lt (dimension (entry D k)) (height (entry D k))) :
    Γ ⊢[PRAAx] retainedFillingCount D d ≐ zero :=
  .orE (zero_or_succ (retainedFillingCount D d)) Prf.hyp0
    (tall_column_absurd D d k _ hv.wk hk.wk tall.wk
      (lt_congr (.eqRefl _) Prf.hyp0.eqSymm (Order.lt_succ_of_le (zero_le _))))

/-- A valid diagram with a column taller than its dimension: the original marking search succeeds,
with the empty marking. -/
theorem search_result_of_tall_column (D d k : PTm n) (hv : Γ ⊢[PRAAx] fillingValid D d)
    (hk : Γ ⊢[PRAAx] lt k d)
    (tall : Γ ⊢[PRAAx] lt (dimension (entry D k)) (height (entry D k))) :
    Γ ⊢[PRAAx] searchResult D d :=
  search_result_of_no_fillings D d (no_fillings_of_tall_column D d k hv hk tall)

/-- The empty case closed over its inputs: one derivation with the diagram code, the column count
and the tall column universally quantified in the object language. -/
theorem search_result_of_tall_column_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (fillingValid (var 0) (var 1) ⟶ lt (var 2) (var 1) ⟶
      lt (dimension (entry (var 0) (var 2))) (height (entry (var 0) (var 2))) ⟶
        searchResult (var 0) (var 1)) :=
  closeUniv 3 (.impI (.impI (.impI
    (search_result_of_tall_column _ _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionInvariant
