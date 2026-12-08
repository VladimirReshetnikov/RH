import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiPivotNull

/-!
# The marking search from uniqueness on the pivot degrees

Notation as in `SourceCoefficientReductionSemiReduction`: for source inputs `D`, `U`, `S`, `r`, `c`,
`q` let `d = columnCount (profile S r c)`, `F = familyAt S q c`, `P = rawFibreMarking D U F d`,
`N = length F`, `b = diagramRadix D d`, `H = markedHorizon D P d N`, `R = retainedFillingCount D d`,
`M = increasingTable D P d N`, `B = markedTable D P d N`, `Pv = pivotColumns S b q c`.

`sourcePivotUniqueness D U S r c q` is the formula
`SourceCoefficientReductionSemiPivotNull.pivotUniqueness H b (rowColours S) q M B R N Pv`:

    ∀ X, semiClass X H b (rowColours S) q M B R N ⟶ pivotNull X H Pv N ⟶ rowNull X H.

In words: a coefficient buffer `X` of horizon `H` whose support lies in the union of the supports of
the rows of `M` and of `B` (condition (S)), that is killed by the column-raising derivations `E^τ_k`
for the colours `τ` of the rows below `q` and the columns `k ≤ H` (condition (R)), and whose
coefficients at the pivot degrees `Pv[s]`, `s < N`, of the family are zero, has only zero
coefficients. All three conditions and the conclusion read the coefficients as Gaussian rationals.

Proved, for arbitrary terms in an arbitrary context, under the validity predicate
`sourceInputsValid D U S r c q`:

* `source_uniqueness_of_pivot`: `sourcePivotUniqueness` gives
  `SourceCoefficientReductionSemiReduction.sourceUniqueness`;
* `expansion_rows_of_pivot_uniqueness`: `sourcePivotUniqueness` gives the per-row statement
  `expansionRows M B R (H + 1) N`;
* `search_result_of_pivot_uniqueness`: `sourcePivotUniqueness` gives the original search result
  `searchResult D d`.

`sourcePivotUniqueness` is the only hypothesis besides validity. It is not proved.

## What a proof of `sourcePivotUniqueness` can use, and what it still needs

Available, under the validity predicate:

* every row of `M` and every row of `B` is in the class
  (`SourceCoefficientReductionSemiReduction.increasing_row_in_class`, `family_row_in_class`);
* for a filling that is coloured by row lists of one colour per column and whose heights add up to
  at most `T`, at the radix `succ T`, every `E^τ_k` kills the polynomial of every prefix of the
  columns (`SourceCoefficientReductionSemiFilling.column_raising_kills_filling`), and kills the minor
  of every column (`SourceCoefficientReductionSemiMinor.column_raising_kills_column`);
* the class is closed under the combinations `M[i] - (A · B)[i]`
  (`SourceCoefficientReductionSemiResidual.residual_supported`, `residual_raised`), and condition (R)
  is closed under combinations of any number of rows
  (`SourceCoefficientReductionSemiSpan.span_killed`);
* the pivot identity `B[t][Pv[s]] = [t = s]` for `t ≤ s`
  (`SourceCoefficientReductionPivotIdentity.raw_pivot_identity`) and the description of the top layer
  of a family row (`SourceCoefficientReductionPivotProduct`).

Not proved; the statements are those of `SourceCoefficientReductionSemiEuler`, in the terms of this
development:

1. Condition (W) for the monomials of a filling. For a coloured filling `F` of `D` columns
   (`colouredFilling F Rw Rc κs q D`, `heightSum F D ≤ T`), a prefix `d ≤ D` and a degree `e` with
   `exponentCoefficient (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) e` not zero:
   for every colour `τ` and every column ordinal `k`,

       Σ_{a < q} eqb Rc[a] τ · dg (succ T) (pairT a k) e = Σ_{j < d} eqb κs[j] τ · [k < sndT F[j]].

   Together with `SourceCoefficientReductionPivotDigits.supported_counts` (the degree is the sum of
   the powers of its labels, of total multiplicity the total height) this turns condition (S) into
   the weight condition: a buffer of the class is a polynomial in the variables `x_{a,k}`, `a < q`,
   of the weight of the cell. The proof is the induction on `d` of
   `column_raising_kills_filling` with the digits of a word address
   (`SourceCoefficientReductionSemiLowAddress.address_digit`, stated there for the column ordinals
   `k + 1`) in place of the derivation.
2. The interlacing bound (statement 4 (a)). For `X` in the class of the cell `(q + 1, c)` and the
   last row `u = q`: if `ω₀` is the largest row projection `degreeRowProjection b e N u B'` of a
   degree `e` with `X[e]` not zero, then `ω₀ = upperRowCode p w` for an interlacing word `w` of the
   profile `p`. It needs the lowering operator `F = Σ_a x_{a,k+1} ∂/∂x_{a,k}` and the identity
   `E F^n X = n (m - n + 1) F^(n-1) X` for `X` in the class.
3. The top layer (statement 4 (b)). The buffer `G[e'] = X[e' + topPrefix b p w u (columnCount p)]` is
   in the class of the child cell `(q, childAddress p w)`. For condition (R) this is the comparison
   of the coefficients of `E^τ_k X` at the degrees `d + topPrefix …`.
4. The induction on `q` for the bounded formula `pivotUniqueness`, in which the cell and the buffer
   are replaced by the child cell and the top layer `G` of 3 for the largest `ω₀`: `G` vanishes at
   the pivot degrees of the child family by
   `SourceCoefficientReductionPivotProduct.child_top_coefficient` and is not null if `X` is not.
   The base `q = 0` is statement 3 of `SourceCoefficientReductionSemiEuler`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiPivotReduction

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open SourceCoefficientReductionCertificate (increasingTable pivot_triangular_of_identity)
open SourceCoefficientReductionExpansionRows (expansionRows)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionInverseCap (markedHorizon markedTable)
open SourceCoefficientReductionPivotIdentity (pivotColumns raw_pivot_identity)
open SourceCoefficientReductionPivotInverse (pivotTable pivot_system_of_triangular)
open SourceCoefficientReductionSearch (searchResult)
open SourceCoefficientReductionSemiPivotNull (pivotUniqueness uniqueness_of_pivot_uniqueness)
open SourceCoefficientReductionSemiReduction
  (sourceUniqueness expansion_rows_of_source_uniqueness search_result_of_uniqueness)
open TerminalBorderingColumns (columnCount)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalSourceFamilyTable (profile familyAt rowColours)
open TerminalSourceRawFibreMarking (rawFibreMarking)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Uniqueness on the pivot degrees in the class of semi-invariant rows of the cell `(q, c)`: every
coefficient buffer of the horizon of the marked table that satisfies conditions (S) and (R) and has
zero coefficients at the pivot degrees of the family is null. -/
def sourcePivotUniqueness (D U S r c q : PTm n) : Fm PTm n :=
  pivotUniqueness
    (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (diagramRadix D (columnCount (profile S r c))) (rowColours S) q
    (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (retainedFillingCount D (columnCount (profile S r c))) (length (familyAt S q c))
    (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c)

/-- Under the validity predicate, uniqueness on the pivot degrees gives uniqueness against the
triangular right inverse of the marked table. -/
theorem source_uniqueness_of_pivot (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (unique : Γ ⊢[PRAAx] sourcePivotUniqueness D U S r c q) : Γ ⊢[PRAAx] sourceUniqueness D U S r c q :=
  uniqueness_of_pivot_uniqueness
    (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (pivotTable
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c) (length (familyAt S q c)))
    (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c) _ _ _ _ _ _ _ _
    (pivot_system_of_triangular _ _ _ _
      (pivot_triangular_of_identity _ (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c))
        (length (familyAt S q c)) _ _ (raw_pivot_identity D U S r c q valid)))
    unique

/-- Under the validity predicate, uniqueness on the pivot degrees gives the per-row expansion
statement: every increasing-filling row is a combination of the rows of the family. -/
theorem expansion_rows_of_pivot_uniqueness (D U S r c q : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (unique : Γ ⊢[PRAAx] sourcePivotUniqueness D U S r c q) :
    Γ ⊢[PRAAx] expansionRows
      (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (retainedFillingCount D (columnCount (profile S r c)))
      (succ (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))))
      (length (familyAt S q c)) :=
  expansion_rows_of_source_uniqueness D U S r c q valid (source_uniqueness_of_pivot D U S r c q valid unique)

/-- Under the validity predicate of the source inputs, uniqueness on the pivot degrees in the class
of semi-invariant rows gives the original result of the marking search. It is the only hypothesis
besides validity. -/
theorem search_result_of_pivot_uniqueness (D U S r c q : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (unique : Γ ⊢[PRAAx] sourcePivotUniqueness D U S r c q) :
    Γ ⊢[PRAAx] searchResult D (columnCount (profile S r c)) :=
  search_result_of_uniqueness D U S r c q valid (source_uniqueness_of_pivot D U S r c q valid unique)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiPivotReduction
