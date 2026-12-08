import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionInverseCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionIntegralCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionCount

/-!
# The integral certificate from a pivot list and the expansion identity

For a diagram `D` with a marking `P` of `count` rows, let `B` be the marked coefficient table
(`markedTable D P d count`), `M` the coefficient table of all increasing fillings
(`increasingTable D P d count`), both at the common horizon `H`, and let `Pv` be a sequence of
`count` coefficient columns. Two hypotheses are used:

* `pivotIdentity B Pv count (H + 1)`: every `Pv[s]` is at most `H`, and for `t ≤ s < count` the
  coefficient of the marked row `t` at the column `Pv[s]` is the identity entry `delta t s`;
* the expansion identity `(M · U) · B = M`, cell by cell, where `U = markedInverse D P d count Pv`
  is the triangular inverse computed from `B` and `Pv`
  (`expansionIdentity D P d count Pv`).

`certificate_of_pivots_and_expansion`: under these two hypotheses the bounded existential
statement of the certificate search holds, with the bounds computed by the original program. The
inverse witness is `markedInverse D P d count Pv` and the expansion witness is the signed table of
`M · U`; both are terms, and their code bounds are proved here. Integrality of the cells of `B`
below the diagonal and of the cells of `M` is not a hypothesis: it is
`SourceCoefficientReductionIntegralCoefficients.coefficient_table_integral`.

`search_result_of_pivots_and_expansion`: for the raw-order marking of the computed family, under
the validity predicate of the source inputs, the same two hypotheses give the original search
result.

Neither hypothesis is proved here for the computed family.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionCertificate

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta subst_delta)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open SourceCoefficientReductionCount (search_result_of_raw_inverse_expansion)
open SourceCoefficientReductionExpansionTable
  (tableIntegral subst_tableIntegral rowIntegral expansionTable subst_expansionTable expansion_product_at
    expansion_code_lt)
open SourceCoefficientReductionIntegerReading (integral)
open SourceCoefficientReductionIntegralCoefficients (coefficient_table_integral coefficient_table_integer_le)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionInverseCap
  (markedHorizon subst_markedHorizon markedTable subst_markedTable markedInverse subst_markedInverse
    marked_right_inverse marked_table_lt_cap entry_cap_ge)
open SourceCoefficientReductionPivotInverse
  (pivotTriangular pivotRows pivotRow pivot_inverse_small)
open SourceCoefficientReductionSearch (searchResult)
open SourceCoefficientReductionTriangularIdentity (pivotsBelow subst_pivotsBelow)
open TerminalBorderingColumns (columnCount)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingCoefficientCap (diagramCoefficientCap)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalFillingSearchProgram
  (inverseEntryCap expansionEntryCap diagramInverseSearchBound diagramExpansionSearchBound)
open TerminalIntegralCertificateSearch (boundedCertificate diagram_search_of_witness diagram_search_success_iff)
open TerminalIntegralCoefficientCertificate (integerTable subst_integerTable certificate_reflect diagramCertificateBit)
open TerminalSourceFamilyTable (profile familyAt)
open TerminalSourceRawFibreMarking (rawFibreMarking)
open TerminalWeylCoefficientSplit (coefficientAgreement subst_coefficientAgreement equalRow agreement_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The pivot hypothesis -/

/-- Row `t` has the identity entries at the pivot columns from its own on. -/
def upperIdentityRow (B Pv N t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ (le (Syn.shift t) (var 0) ⟶
    recode (cell (Syn.shift B) (Syn.shift t) (entry (Syn.shift Pv) (var 0))) ≐ delta (Syn.shift t) (var 0)))

/-- Every row below `N` satisfies `upperIdentityRow`. -/
def upperIdentity (B Pv N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ upperIdentityRow (Syn.shift B) (Syn.shift Pv) (Syn.shift N) (var 0))

ipra_subst upperIdentityRow [subst_up_shift', subst_lt, subst_le, subst_recode, subst_cell, subst_entry,
  subst_delta]
ipra_subst upperIdentity [subst_up_shift', subst_lt, subst_upperIdentityRow]

/-- The pivot columns are below `L`, and the table `B` has the identity entries `delta t s` at the
cells `(t, Pv[s])` with `t ≤ s < N`. -/
def pivotIdentity (B Pv N L : PTm n) : Fm PTm n := pivotsBelow Pv N L ⋏ upperIdentity B Pv N

ipra_subst pivotIdentity [subst_pivotsBelow, subst_upperIdentity]

theorem pivot_identity_at (B Pv N L t s : PTm n) (h : Γ ⊢[PRAAx] pivotIdentity B Pv N L)
    (ht : Γ ⊢[PRAAx] lt t N) (hs : Γ ⊢[PRAAx] lt s N) (hts : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] recode (cell B t (entry Pv s)) ≐ delta t s := by
  have rows : Γ ⊢[PRAAx] upperIdentity B Pv N := h.andE₂
  have row : Γ ⊢[PRAAx] upperIdentityRow B Pv N t := by ipra_elim rows at t with [ht] using [upperIdentity]
  ipra_elim row at s with [hs, hts] using [upperIdentityRow]

private theorem pivot_row_of_identity (F b d count H Pv t s : PTm n)
    (h : Γ ⊢[PRAAx] pivotIdentity (coefficientTable F b d count H) Pv count (succ H))
    (ht : Γ ⊢[PRAAx] lt t count) (hs : Γ ⊢[PRAAx] lt s count) :
    Γ ⊢[PRAAx] (le t s ⟶ recode (cell (coefficientTable F b d count H) t (entry Pv s)) ≐ delta t s) ⋏
      (lt s t ⟶ integral (cell (coefficientTable F b d count H) t (entry Pv s))) := by
  have below : Γ ⊢[PRAAx] lt (entry Pv s) (succ H) := by
    have all : Γ ⊢[PRAAx] pivotsBelow Pv count (succ H) := h.andE₁
    ipra_elim all at s with [hs] using [pivotsBelow]
  exact .andI (.impI (pivot_identity_at _ Pv count (succ H) t s h.wk ht.wk hs.wk Prf.hyp0))
    (.impI (coefficient_table_integral F b d count H t (entry Pv s) ht.wk (Order.le_of_lt_succ below).wk))

/-- A coefficient table with the identity entries on and above the diagonal of its pivot columns is
unitriangular there with integral cells below the diagonal. -/
theorem pivot_triangular_of_identity (F b d count H Pv : PTm n)
    (h : Γ ⊢[PRAAx] pivotIdentity (coefficientTable F b d count H) Pv count (succ H)) :
    Γ ⊢[PRAAx] pivotTriangular (coefficientTable F b d count H) Pv count (succ H) := by
  refine .andI h.andE₁ ?_
  unfold pivotRows pivotRow
  ipra_enter [ht, hs] with [h] using [subst_pivotIdentity, subst_coefficientTable, ConciseIPRA.PTm.subst_succ]
  exact pivot_row_of_identity _ _ _ _ _ _ (var 1) (var 0) h ht hs

/-- The cells of a coefficient table are integral with absolute value at most its code. -/
theorem coefficient_table_bounded (F b d count H : PTm n) :
    Γ ⊢[PRAAx] tableIntegral (coefficientTable F b d count H) count (succ H) (coefficientTable F b d count H) := by
  unfold tableIntegral rowIntegral
  ipra_enter [hi, hc] using [subst_coefficientTable, ConciseIPRA.PTm.subst_succ]
  exact .andI (coefficient_table_integral _ _ _ _ _ (var 1) (var 0) hi (Order.le_of_lt_succ hc))
    (coefficient_table_integer_le _ _ _ _ _ (var 1) (var 0) hi (Order.le_of_lt_succ hc))

/-! ## The expansion hypothesis and the certificate -/

/-- The coefficient table of all increasing fillings of a diagram, at the common horizon with the
marking `P`. This is the table `M` that `diagramCertificateBit D P (diagramRadix D d) d count`
reads. -/
def increasingTable (D P d count : PTm n) : PTm n :=
  coefficientTable (increasingPolynomials D d) (diagramRadix D d) d (retainedFillingCount D d)
    (markedHorizon D P d count)

ipra_subst increasingTable [subst_coefficientTable, subst_increasingPolynomials, subst_diagramRadix,
  subst_retainedFillingCount, subst_markedHorizon]

/-- The expansion identity `(M · U) · B = M`, cell by cell, for the triangular inverse `U` of the
marked table `B` on the pivot columns `Pv`. -/
def expansionIdentity (D P d count Pv : PTm n) : Fm PTm n :=
  coefficientAgreement
    (rightMap (rightMap (increasingTable D P d count)
        (integerTable (markedInverse D P d count Pv) (succ (markedHorizon D P d count)) count)
        (retainedFillingCount D d) (succ (markedHorizon D P d count)) count)
      (markedTable D P d count) (retainedFillingCount D d) count (succ (markedHorizon D P d count)))
    (increasingTable D P d count) (retainedFillingCount D d) (succ (markedHorizon D P d count))

/-- The expansion witness: the signed table of `M · U`. -/
def markedExpansion (D P d count Pv : PTm n) : PTm n :=
  expansionTable (increasingTable D P d count) (markedInverse D P d count Pv) (retainedFillingCount D d)
    (succ (markedHorizon D P d count)) count

private theorem expansion_cap (D P d count : PTm n) :
    Γ ⊢[PRAAx] le (succ (markedHorizon D P d count) *
        (increasingTable D P d count * pw (succ (markedTable D P d count)) (pred count)))
      (expansionEntryCap count (succ (markedHorizon D P d count)) (diagramCoefficientCap D P d count)) := by
  have table : Γ ⊢[PRAAx] le (increasingTable D P d count) (diagramCoefficientCap D P d count) :=
    le_trans (le_add_right _ _) (le_succ_self _)
  unfold expansionEntryCap
  exact Common.mul_le_mul (le_refl _)
    (Common.mul_le_mul table (entry_cap_ge count _ _ _ (marked_table_lt_cap D P d count)))

private theorem witness_agreement (M U B R L N A : PTm n) (hM : Γ ⊢[PRAAx] tableIntegral M R L A)
    (he : Γ ⊢[PRAAx] coefficientAgreement (rightMap (rightMap M (integerTable U L N) R L N) B R N L) M R L) :
    Γ ⊢[PRAAx] coefficientAgreement (rightMap (integerTable (expansionTable M U R L N) R N) B R N L) M R L := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi, hj] with [hM, he] using [subst_tableIntegral, subst_coefficientAgreement, subst_rightMap,
    subst_integerTable, subst_expansionTable]
  exact (recode_congr (expansion_product_at _ _ _ _ _ _ _ _ (var 1) (var 0) hM hi hj)).eqTrans
    (agreement_at _ _ _ _ (var 1) (var 0) he hi hj)

/-- The pivot identities and the expansion identity give the bounded certificate of the original
search, for an arbitrary marking. -/
theorem certificate_of_pivots_and_expansion (D P d count Pv : PTm n)
    (hp : Γ ⊢[PRAAx] pivotIdentity (markedTable D P d count) Pv count (succ (markedHorizon D P d count)))
    (he : Γ ⊢[PRAAx] expansionIdentity D P d count Pv) :
    Γ ⊢[PRAAx] boundedCertificate D P (diagramRadix D d) d count
      (diagramInverseSearchBound D P d count) (diagramExpansionSearchBound D P d count) := by
  have triangular := pivot_triangular_of_identity _ (diagramRadix D d) d count (markedHorizon D P d count) Pv hp
  have inverse := marked_right_inverse D P d count Pv triangular
  have integralM := coefficient_table_bounded (Γ := Γ) (increasingPolynomials D d) (diagramRadix D d) d
    (retainedFillingCount D d) (markedHorizon D P d count)
  have small := pivot_inverse_small (markedTable D P d count) Pv count (succ (markedHorizon D P d count))
    triangular
  have expansionBound : Γ ⊢[PRAAx] lt (markedExpansion D P d count Pv) (diagramExpansionSearchBound D P d count) :=
    expansion_code_lt _ _ _ _ _ _ _ _ integralM small (expansion_cap D P d count)
  have pass : Γ ⊢[PRAAx] diagramCertificateBit D P (diagramRadix D d) d count
      (markedInverse D P d count Pv) (markedExpansion D P d count Pv) ≐ one :=
    (certificate_reflect _ _ _ _ _ _ _).iffMpr
      (.andI inverse.andE₂ (witness_agreement _ _ _ _ _ _ _ integralM he))
  exact (diagram_search_success_iff D P (diagramRadix D d) d count _ _).iffMp
    (diagram_search_of_witness D P (diagramRadix D d) d count _ _ _ _ inverse.andE₁ expansionBound pass)

/-- For the raw-order marking of the computed family, under the validity predicate of the source
inputs, the pivot identities and the expansion identity give the original search result. -/
theorem search_result_of_pivots_and_expansion (D U S r c q Pv : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (hp : Γ ⊢[PRAAx] pivotIdentity
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))) Pv (length (familyAt S q c))
      (succ (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))))
    (he : Γ ⊢[PRAAx] expansionIdentity D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)) Pv) :
    Γ ⊢[PRAAx] searchResult D (columnCount (profile S r c)) :=
  search_result_of_raw_inverse_expansion D U S r c q valid
    (certificate_of_pivots_and_expansion D _ (columnCount (profile S r c)) (length (familyAt S q c)) Pv hp he)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionCertificate
