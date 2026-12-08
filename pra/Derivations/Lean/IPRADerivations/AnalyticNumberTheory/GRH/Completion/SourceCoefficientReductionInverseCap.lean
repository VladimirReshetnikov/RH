import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSearchProgram

/-!
# The triangular inverse of the marked coefficient table fits the inverse search bound

The certificate search for a diagram `D` with marking `P` scans inverse codes below
`diagramInverseSearchBound D P d count`. That bound is the signed-table bound with the entry cap
`inverseEntryCap count (H + 1) C`, where `H` is the common coefficient horizon and `C` is
`diagramCoefficientCap D P d count`, one plus the sum of the codes of the two coefficient tables.

Statements, for arbitrary terms in an arbitrary context:

* `cell_integer_le_table`: an integer read from a cell of a table is at most the code of the
  table in absolute value (the object form of
  `TerminalFillingCoefficientCap.natAbs_le_cell_table_code`);
* `marked_table_lt_cap`: the code of the marked coefficient table is below the coefficient cap;
* `entry_cap_ge`: `(M + 1) ^ (N - 1) ≤ inverseEntryCap N cols C` whenever `M + 1 ≤ C`;
* `marked_right_inverse`: if the marked coefficient table is unitriangular on a list `Pv` of pivot
  columns with integral cells below the diagonal (`pivotTriangular`), then the signed table
  `markedInverse D P d count Pv` is below `diagramInverseSearchBound D P d count` and is a right
  inverse of the marked coefficient table in the format read by `diagramCertificateBit`.

The hypothesis `pivotTriangular` of the last statement is not proved here for any marking.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionInverseCap

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open SourceCoefficientReductionIntegerReading (integerPos integerNeg integer_parts_le)
open SourceCoefficientReductionPivotInverse (pivotTriangular pivotInverse subst_pivotInverse pivot_right_inverse)
open SourceCoefficientReductionSignedScalar (signed)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix entry_le_code)
open TerminalFillingCoefficientCap (diagramCoefficientCap)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalFillingPolynomialRows (commonHorizon subst_commonHorizon coefficientTable subst_coefficientTable)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalFillingSearchProgram (inverseEntryCap diagramInverseSearchBound)
open TerminalIntegralCoefficientCertificate (integerTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- An integer read from a cell of a table is at most the code of the table in absolute value. -/
theorem cell_integer_le_table (A i j p r : PTm n) (h : Γ ⊢[PRAAx] recode (cell A i j) ≐ signed p r) :
    Γ ⊢[PRAAx] le (integerPos (cell A i j) + integerNeg (cell A i j)) A :=
  le_trans (integer_parts_le _ p r h) (le_trans (entry_le_code (entry A i) j) (entry_le_code A i))

private theorem predecessor_le (j : PTm n) : Γ ⊢[PRAAx] le (pred j) j := by
  refine .orE (zero_or_succ j) ?_ ?_
  · exact le_congr ((congrPred Prf.hyp0).eqTrans pred_zero).eqSymm Prf.hyp0.eqSymm (le_refl zero)
  · exact le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_succ_self _)

/-- The inverse entry cap of the search dominates the entry bound of the triangular inverse. -/
theorem entry_cap_ge (N cols C M : PTm n) (h : Γ ⊢[PRAAx] le (succ M) C) :
    Γ ⊢[PRAAx] le (pw (succ M) (pred N)) (inverseEntryCap N cols C) := by
  have base : Γ ⊢[PRAAx] le one C := le_trans (Common.one_le_succ M) h
  have powers : Γ ⊢[PRAAx] le (pw (succ M) (pred N)) (pw C N) :=
    le_trans (pw_le_pw (pred N) h) (pw_le_pw_exp base (predecessor_le N))
  have scaled : Γ ⊢[PRAAx] le (pw C N) (factorial N * pw C N) :=
    le_congr (one_mul _) (.eqRefl _)
      (Common.mul_le_mul (Common.one_le_of_pos (AnalyticNumberTheory.Primes.fact_pos N)) (le_refl _))
  unfold inverseEntryCap
  exact le_trans powers (le_trans scaled (le_add_right _ _))

/-- The common coefficient horizon of the increasing and the marked rows of a diagram. -/
def markedHorizon (D P d count : PTm n) : PTm n :=
  commonHorizon (increasingPolynomials D d) (diagramPolynomials D P d count) (diagramRadix D d) d
    (retainedFillingCount D d) count

/-- The coefficient table of the marked rows of a diagram, at the common horizon. This is the
table `B` that `diagramCertificateBit D P (diagramRadix D d) d count` reads. -/
def markedTable (D P d count : PTm n) : PTm n :=
  coefficientTable (diagramPolynomials D P d count) (diagramRadix D d) d count (markedHorizon D P d count)

ipra_subst markedHorizon [subst_commonHorizon, subst_increasingPolynomials, subst_diagramPolynomials,
  subst_diagramRadix, subst_retainedFillingCount]
ipra_subst markedTable [subst_coefficientTable, subst_diagramPolynomials, subst_diagramRadix, subst_markedHorizon]

/-- The code of the marked coefficient table is below the coefficient cap of the search. -/
theorem marked_table_lt_cap (D P d count : PTm n) :
    Γ ⊢[PRAAx] le (succ (markedTable D P d count)) (diagramCoefficientCap D P d count) :=
  Common.succ_le_succ (le_add_left _ _)

/-- The signed table computed by forward substitution from the marked coefficient table on the
pivot columns `Pv`. -/
def markedInverse (D P d count Pv : PTm n) : PTm n :=
  pivotInverse (markedTable D P d count) Pv count (succ (markedHorizon D P d count))

ipra_subst markedInverse [subst_pivotInverse, subst_markedTable, subst_markedHorizon, ConciseIPRA.PTm.subst_succ]

/-- If the marked coefficient table is unitriangular on the pivot columns `Pv`, with integral cells
below the diagonal, then `markedInverse D P d count Pv` is below the inverse bound of the
certificate search and is a right inverse of the marked coefficient table. -/
theorem marked_right_inverse (D P d count Pv : PTm n)
    (h : Γ ⊢[PRAAx] pivotTriangular (markedTable D P d count) Pv count (succ (markedHorizon D P d count))) :
    Γ ⊢[PRAAx] lt (markedInverse D P d count Pv) (diagramInverseSearchBound D P d count) ⋏
      identityCells (rightMap (markedTable D P d count)
        (integerTable (markedInverse D P d count Pv) (succ (markedHorizon D P d count)) count)
        count (succ (markedHorizon D P d count)) count) count :=
  pivot_right_inverse (markedTable D P d count) Pv count (succ (markedHorizon D P d count))
    (inverseEntryCap count (succ (markedHorizon D P d count)) (diagramCoefficientCap D P d count)) h
    (entry_cap_ge count _ _ _ (marked_table_lt_cap D P d count))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionInverseCap
