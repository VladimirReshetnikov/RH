import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueWeightClass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiPivotReduction

/-!
# The marking search from uniqueness on the pivot degrees among the rows of the weight of the cell

Notation as in `SourceCoefficientReductionSemiPivotReduction`: for source inputs `D`, `U`, `S`, `r`,
`c`, `q` let `d = columnCount (profile S r c)`, `F = familyAt S q c`, `P = rawFibreMarking D U F d`,
`N = length F`, `b = diagramRadix D d`, `H = markedHorizon D P d N`, `R = retainedFillingCount D d`,
`M = increasingTable D P d N`, `B = markedTable D P d N`, `Pv = pivotColumns S b q c`.

`sourceWeightedUniqueness D U S r c q` is the formula

    ∀ X, semiClass X H b (rowColours S) q M B R N ⟶
      weightClass X H b (rowColours S) q D (columnColours S) d ⟶ pivotNull X H Pv N ⟶ rowNull X H.

In words: a coefficient buffer `X` of horizon `H` that satisfies conditions (S) and (R) of the class
and condition (W), that is, for the colour `τ` of every row below `q` and every column ordinal
`k ≤ H`, at every degree `e` with a nonzero coefficient

    Σ_{a < q} eqb (rowColours S)[a] τ · dg b (pairT a k) e = Σ_{j < d} eqb (columnColours S)[j] τ · sg (height D[j] - k),

and whose coefficients at the pivot degrees of the family are zero, is null.

Proved, for arbitrary terms in an arbitrary context, under the validity predicate
`sourceInputsValid D U S r c q`:

* `pivot_uniqueness_of_weighted`: `sourceWeightedUniqueness` gives
  `SourceCoefficientReductionSemiPivotReduction.sourcePivotUniqueness`, because condition (S) implies
  condition (W) (`SourceCoefficientReductionUniqueWeightClass.source_class_weight`);
* `search_result_of_weighted_uniqueness`: `sourceWeightedUniqueness` gives the original search result
  `searchResult D d`.

`sourceWeightedUniqueness` is the only hypothesis besides validity. It is not proved.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueWeightReduction

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open SourceCoefficientReductionCertificate (increasingTable subst_increasingTable)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionInverseCap (markedHorizon subst_markedHorizon markedTable subst_markedTable)
open SourceCoefficientReductionPivotIdentity (subst_sourceInputsValid pivotColumns subst_pivotColumns)
open SourceCoefficientReductionSearch (searchResult)
open SourceCoefficientReductionSemiClass (semiClass subst_semiClass rowNull subst_rowNull)
open SourceCoefficientReductionSemiPivotNull (pivotNull subst_pivotNull pivotUniqueness)
open SourceCoefficientReductionSemiPivotReduction (sourcePivotUniqueness search_result_of_pivot_uniqueness)
open SourceCoefficientReductionUniqueWeightClass (weightClass subst_weightClass source_class_weight)
open TerminalBorderingColumns (columnCount subst_columnCount)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceFamilyTable
  (profile subst_profile familyAt rowColours subst_rowColours columnColours subst_columnColours)
open TerminalSourceRawFibreMarking (rawFibreMarking subst_rawFibreMarking)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every buffer of the class that satisfies the weight condition and whose coefficients at the
pivot columns are zero is null. -/
def weightedPivotUniqueness (H b Rc q M B R N Pv D κs d : PTm n) : Fm PTm n :=
  .all (semiClass (var 0) (Syn.shift H) (Syn.shift b) (Syn.shift Rc) (Syn.shift q) (Syn.shift M) (Syn.shift B)
      (Syn.shift R) (Syn.shift N) ⟶
    weightClass (var 0) (Syn.shift H) (Syn.shift b) (Syn.shift Rc) (Syn.shift q) (Syn.shift D) (Syn.shift κs)
      (Syn.shift d) ⟶
    pivotNull (var 0) (Syn.shift H) (Syn.shift Pv) (Syn.shift N) ⟶ rowNull (var 0) (Syn.shift H))

ipra_subst weightedPivotUniqueness [subst_up_shift', subst_semiClass, subst_weightClass, subst_pivotNull,
  subst_rowNull]

theorem weighted_pivot_uniqueness_at (H b Rc q M B R N Pv D κs d X : PTm n)
    (h : Γ ⊢[PRAAx] weightedPivotUniqueness H b Rc q M B R N Pv D κs d)
    (member : Γ ⊢[PRAAx] semiClass X H b Rc q M B R N) (weight : Γ ⊢[PRAAx] weightClass X H b Rc q D κs d)
    (null : Γ ⊢[PRAAx] pivotNull X H Pv N) : Γ ⊢[PRAAx] rowNull X H := by
  ipra_elim h at X with [member, weight, null] using [weightedPivotUniqueness, subst_semiClass, subst_weightClass,
    subst_pivotNull, subst_rowNull]

/-- Uniqueness on the pivot degrees among the rows of the class of the cell `(q, c)` that satisfy
the weight condition of the cell. -/
def sourceWeightedUniqueness (D U S r c q : PTm n) : Fm PTm n :=
  weightedPivotUniqueness
    (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (diagramRadix D (columnCount (profile S r c))) (rowColours S) q
    (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (retainedFillingCount D (columnCount (profile S r c))) (length (familyAt S q c))
    (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c)
    D (columnColours S) (columnCount (profile S r c))

ipra_subst sourceWeightedUniqueness [subst_weightedPivotUniqueness, subst_markedHorizon, subst_rawFibreMarking,
  subst_familyAt, subst_columnCount, subst_profile, subst_length, subst_diagramRadix, subst_rowColours,
  subst_increasingTable, subst_markedTable, subst_retainedFillingCount, subst_pivotColumns,
  subst_columnColours]

/-- Under the validity predicate, uniqueness among the rows of the weight of the cell gives
uniqueness on the pivot degrees in the class. -/
theorem pivot_uniqueness_of_weighted (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (unique : Γ ⊢[PRAAx] sourceWeightedUniqueness D U S r c q) :
    Γ ⊢[PRAAx] sourcePivotUniqueness D U S r c q := by
  unfold sourcePivotUniqueness pivotUniqueness
  ipra_enter [member, null] with [valid, unique] using [subst_sourceInputsValid, subst_sourceWeightedUniqueness,
    subst_semiClass, subst_pivotNull, subst_rowNull, subst_markedHorizon, subst_rawFibreMarking, subst_familyAt,
    subst_columnCount, subst_profile, subst_length, subst_diagramRadix, subst_rowColours, subst_increasingTable,
    subst_markedTable, subst_retainedFillingCount, subst_pivotColumns]
  exact weighted_pivot_uniqueness_at _ _ _ _ _ _ _ _ _ _ _ _ (var 0) unique member
    (source_class_weight _ _ _ _ _ _ (var 0) valid member.andE₁) null

/-- Under the validity predicate of the source inputs, uniqueness on the pivot degrees among the
rows of the class that satisfy the weight condition of the cell gives the original result of the
marking search. It is the only hypothesis besides validity. -/
theorem search_result_of_weighted_uniqueness (D U S r c q : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (unique : Γ ⊢[PRAAx] sourceWeightedUniqueness D U S r c q) :
    Γ ⊢[PRAAx] searchResult D (columnCount (profile S r c)) :=
  search_result_of_pivot_uniqueness D U S r c q valid (pivot_uniqueness_of_weighted D U S r c q valid unique)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueWeightReduction
