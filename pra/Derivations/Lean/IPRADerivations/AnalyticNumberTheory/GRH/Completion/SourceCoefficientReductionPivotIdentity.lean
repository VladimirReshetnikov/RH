import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotTriangular
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionCertificate

/-!
# The pivot identities of the raw-order marking of the computed family

For source inputs `D`, `U`, `S`, `r`, `c`, `q`, let `d = columnCount (profile S r c)`,
`F = familyAt S q c`, `P = rawFibreMarking D U F d`, `B = markedTable D P d (length F)` the marked
coefficient table and `H = markedHorizon D P d (length F)` its horizon.

`pivotColumns S b q c` is the list of the pivot degrees of the members of the family:
its entry `s` is `pivotDegree S b c F[s]`.

Proved, for arbitrary terms in an arbitrary context:

* `raw_pivot_identity`: under the validity predicate `sourceInputsValid D U S r c q`, the pivot
  hypothesis of the certificate reduction holds for the pivot columns at the diagram radix,
  `pivotIdentity B (pivotColumns S (diagramRadix D d) q c) (length F) (H + 1)`: every pivot degree is
  at most `H`, and the marked row `t` has the coefficient `delta t s` at the pivot degree of every
  row `s` from `t` on. `raw_pivot_identity_closed` is the same statement with the six inputs
  universally quantified in the object language.
* `search_result_of_expansion`: under the validity predicate, the expansion identity
  `expansionIdentity D P d (length F) (pivotColumns S (diagramRadix D d) q c)` gives the original
  search result. The expansion identity is the only remaining hypothesis; it is not proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotIdentity

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta subst_delta delta_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalCurveFibers (gaussian_one_nonzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open SourceCoefficientReductionCertificate
  (pivotIdentity upperIdentity upperIdentityRow expansionIdentity search_result_of_pivots_and_expansion)
open SourceCoefficientReductionInvariant (sourceInputsValid subst_sourceFibreSound)
open SourceCoefficientReductionInverseCap (markedHorizon subst_markedHorizon markedTable subst_markedTable)
open SourceCoefficientReductionPivotDiagram (marked_cell_member supported_degree_le_marked height_total_le_degree)
open SourceCoefficientReductionPivotMember (memberFilling pivotDegree subst_pivotDegree heightTotal)
open SourceCoefficientReductionPivotProduct (prefixCoefficient)
open SourceCoefficientReductionPivotTriangular (memberCoefficient prefix_coefficient_columns pivot_cell_at)
open SourceCoefficientReductionSearch (searchResult)
open SourceCoefficientReductionTriangularIdentity (pivotsBelow)
open TerminalBorderingColumns (columnCount subst_columnCount input_column_count)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix diagramDegree)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open TerminalFillingProductAction (subst_fillingValid)
open TerminalSourceColourCoverage (subst_sourceFibreComplete)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceFamilyTable (tableSize subst_tableSize profile subst_profile familyAt columns)
open TerminalSourceRawBranchLayout (subst_tableDiagramShape)
open TerminalSourceRawFibreMarking (rawFibreMarking subst_rawFibreMarking)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst sourceInputsValid [subst_lt, subst_tableSize, subst_fillingValid, subst_columnCount, subst_profile,
  subst_tableDiagramShape, subst_sourceFibreComplete, subst_sourceFibreSound]

/-! ## The pivot columns -/

/-- The entry program of `pivotColumns`. -/
def pivotColumnsBody : PTm 2 :=
  pivotDegree (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (sndT (var 1))))
    (entry (familyAt (fstT (var 1)) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))) (var 0))

/-- The pivot degrees of the members of the family `familyAt S q c` at the radix `b`, in the raw
order of the family. -/
def pivotColumns (S b q c : PTm n) : PTm n :=
  sequence pivotColumnsBody (length (familyAt S q c)) (pairT S (pairT b (pairT q c)))

ipra_subst pivotColumns [subst_sequence, subst_length, subst_familyAt, subst_pairT]

/-- The entry `s` of the pivot columns is the pivot degree of the member `s`. -/
theorem pivot_columns_at (S b q c s : PTm n) (hs : Γ ⊢[PRAAx] lt s (length (familyAt S q c))) :
    Γ ⊢[PRAAx] entry (pivotColumns S b q c) s ≐ pivotDegree S b c (entry (familyAt S q c) s) := by
  refine (sequence_decode pivotColumnsBody hs).eqTrans ?_
  simp only [pivotColumnsBody, inst2, subst_pivotDegree, subst_entry, subst_familyAt, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) S (pairT b (pairT q c))
  have rest := tail.sndE
  ipra_congr (pivotDegree (var 0) (var 1) (var 3) (entry (familyAt (var 0) (var 2) (var 3)) (var 4)) : PTm 5)
    with [fst_pair S (pairT b (pairT q c)), tail.fstE, rest.fstE, rest.sndE, .eqRefl s]
    using [subst_pivotDegree, subst_entry, subst_familyAt]

/-! ## The coefficients of the marked rows at the pivot degrees -/

/-- Under the validity predicate, at the diagram radix, the filling polynomial of the member `t`
has the coefficient `delta t s` at the pivot degree of every member `s` from `t` on. -/
theorem member_pivot_coefficient (D U S r c q t s : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S q c))) (hts : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] exponentCoefficient
        (fillingPolynomial (memberFilling S c (entry (familyAt S q c) t)) (diagramRadix D (columnCount (profile S r c)))
          (columnCount (profile S r c)))
        (fillingHorizon (memberFilling S c (entry (familyAt S q c) t)) (diagramRadix D (columnCount (profile S r c)))
          (columnCount (profile S r c)))
        (pivotDegree S (diagramRadix D (columnCount (profile S r c))) c (entry (familyAt S q c) s)) ≐ delta t s := by
  have colEq : Γ ⊢[PRAAx] columnCount (profile S r c) ≐ columns S := input_column_count _ _ _ _ _
  have law : Γ ⊢[PRAAx] memberCoefficient S (succ (diagramDegree D (columnCount (profile S r c)))) c
      (entry (familyAt S q c) t)
      (pivotDegree S (succ (succ (diagramDegree D (columnCount (profile S r c))))) c (entry (familyAt S q c) s)) ≐
        delta t s :=
    pivot_cell_at S (succ (diagramDegree D (columnCount (profile S r c)))) q c t s valid.andE₁
      (height_total_le_degree D U S r c q valid) hs hts
  have columns : Γ ⊢[PRAAx] prefixCoefficient (memberFilling S c (entry (familyAt S q c) t))
      (succ (succ (diagramDegree D (columnCount (profile S r c))))) (columnCount (profile S r c))
      (pivotDegree S (succ (succ (diagramDegree D (columnCount (profile S r c))))) c (entry (familyAt S q c) s)) ≐
        delta t s :=
    (prefix_coefficient_columns _ _ colEq (.eqRefl _)).eqTrans law
  exact columns

/-- Under the validity predicate, every pivot degree is at most the horizon of the marked table. -/
theorem pivot_column_below (D U S r c q s : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S q c))) :
    Γ ⊢[PRAAx] le (pivotDegree S (diagramRadix D (columnCount (profile S r c))) c (entry (familyAt S q c) s))
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))) := by
  have diag := member_pivot_coefficient D U S r c q s s valid hs (le_refl s)
  have one := diag.eqTrans (Analysis.RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl s)))
  exact supported_degree_le_marked D U S r c q s _ valid hs
    (.impI (.impE gaussian_one_nonzero (one.wk.eqSymm.eqTrans Prf.hyp0)))

/-- Under the validity predicate, the marked row `t` has the coefficient `delta t s` at the pivot
column of every row `s` from `t` on. -/
theorem marked_pivot_cell (D U S r c q t s : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S q c))) (hts : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] recode (cell (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))) t
        (entry (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c) s)) ≐ delta t s := by
  have ht : Γ ⊢[PRAAx] lt t (length (familyAt S q c)) := lt_of_le_of_lt hts hs
  have column := pivot_columns_at S (diagramRadix D (columnCount (profile S r c))) q c s hs
  have read : Γ ⊢[PRAAx] cell (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))) t
        (entry (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c) s) ≐
      cell (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))) t
        (pivotDegree S (diagramRadix D (columnCount (profile S r c))) c (entry (familyAt S q c) s)) :=
    entry_congr (.eqRefl _) column
  have value := (marked_cell_member D U S r c q t _ valid ht (pivot_column_below D U S r c q s valid hs)).eqTrans
    (member_pivot_coefficient D U S r c q t s valid hs hts)
  exact (recode_congr (read.eqTrans value)).eqTrans (recode_eq _ (delta_canonical t s))

/-! ## The pivot identity and the reduction of the search -/

/-- Under the validity predicate of the source inputs, the marked coefficient table of the
raw-order marking of the computed family has the identity entries on and above the diagonal of the
pivot columns, and the pivot columns are within its horizon. -/
theorem raw_pivot_identity (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] pivotIdentity
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c) (length (familyAt S q c))
      (succ (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))) := by
  refine .andI ?_ ?_
  · unfold pivotsBelow
    ipra_enter [hs] with [valid] using [subst_sourceInputsValid, subst_pivotColumns, subst_diagramRadix,
      subst_columnCount, subst_profile, subst_markedHorizon, subst_rawFibreMarking, subst_familyAt, subst_length,
      subst_entry, ConciseIPRA.PTm.subst_succ]
    exact lt_congr (pivot_columns_at _ _ _ _ (var 0) hs).eqSymm (.eqRefl _)
      (Order.lt_succ_of_le (pivot_column_below _ _ _ _ _ _ (var 0) valid hs))
  · unfold upperIdentity upperIdentityRow
    ipra_enter [ht, hs, hts] with [valid] using [subst_sourceInputsValid, subst_pivotColumns, subst_diagramRadix,
      subst_columnCount, subst_profile, subst_markedTable, subst_rawFibreMarking, subst_familyAt, subst_length,
      subst_entry, subst_recode, subst_cell, subst_delta]
    exact marked_pivot_cell _ _ _ _ _ _ (var 1) (var 0) valid hs hts

/-- For the raw-order marking of the computed family, under the validity predicate of the source
inputs, the expansion identity at the pivot columns gives the original search result. The
expansion identity is the only remaining hypothesis. -/
theorem search_result_of_expansion (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (he : Γ ⊢[PRAAx] expansionIdentity D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c))
      (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c)) :
    Γ ⊢[PRAAx] searchResult D (columnCount (profile S r c)) :=
  search_result_of_pivots_and_expansion D U S r c q
    (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c) valid
    (raw_pivot_identity D U S r c q valid) he

/-- The pivot identity closed over its inputs: one derivation with the diagram, the fibre table,
the packed shape, the profile row, the height ordinal and the row count universally quantified in
the object language. -/
theorem raw_pivot_identity_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (sourceInputsValid (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) ⟶
      pivotIdentity
        (markedTable (var 0) (rawFibreMarking (var 0) (var 1) (familyAt (var 2) (var 5) (var 4))
          (columnCount (profile (var 2) (var 3) (var 4)))) (columnCount (profile (var 2) (var 3) (var 4)))
          (length (familyAt (var 2) (var 5) (var 4))))
        (pivotColumns (var 2) (diagramRadix (var 0) (columnCount (profile (var 2) (var 3) (var 4)))) (var 5) (var 4))
        (length (familyAt (var 2) (var 5) (var 4)))
        (succ (markedHorizon (var 0) (rawFibreMarking (var 0) (var 1) (familyAt (var 2) (var 5) (var 4))
          (columnCount (profile (var 2) (var 3) (var 4)))) (columnCount (profile (var 2) (var 3) (var 4)))
          (length (familyAt (var 2) (var 5) (var 4)))))) :=
  closeUniv 6 (.impI (raw_pivot_identity _ _ _ _ _ _ Prf.hyp0))

/-- The reduction of the search closed over its inputs: validity and the expansion identity at the
pivot columns give the original search result. -/
theorem search_result_of_expansion_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (sourceInputsValid (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) ⟶
      expansionIdentity (var 0) (rawFibreMarking (var 0) (var 1) (familyAt (var 2) (var 5) (var 4))
          (columnCount (profile (var 2) (var 3) (var 4)))) (columnCount (profile (var 2) (var 3) (var 4)))
          (length (familyAt (var 2) (var 5) (var 4)))
          (pivotColumns (var 2) (diagramRadix (var 0) (columnCount (profile (var 2) (var 3) (var 4)))) (var 5) (var 4)) ⟶
        searchResult (var 0) (columnCount (profile (var 2) (var 3) (var 4)))) :=
  closeUniv 6 (.impI (.impI (search_result_of_expansion _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotIdentity
