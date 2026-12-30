import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingMinorAction

/-!
# Initial selections in a rectangular determinant

For a selector that reads its own positions, the selected determinant
is the leading minor. The row selection recodes entries, so this
comparison uses equality of Gaussian rational values.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianInitialMinor

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalValueEquality (subst_valueEqual value_equal_of_code equal_values_of_recode_equal)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianScalarRectangularDeterminant (selectedColumns subst_selectedColumns selected_columns_lookup)
open TerminalFillingMinorAction (selectionIn selection_in_at)
open TerminalRowMinor (rowMinor subst_rowMinor row_minor_at)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The selector reads every ordinal in the initial segment in order. -/
def initialColumns (Q h : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift h) ⟶ entry (Syn.shift Q) (var 0) ≐ var 0)

ipra_subst initialColumns [Syn.subst_shift, Syn.shift_subst, subst_lt, subst_entry]

theorem initial_at (P h k : PTm n) (p : Γ ⊢[PRAAx] initialColumns P h)
    (hk : Γ ⊢[PRAAx] lt k h) : Γ ⊢[PRAAx] entry P k ≐ k := by
  ipra_elim p at k with [hk] using [initialColumns,subst_entry]

theorem initial_bound (P h m : PTm n) (p : Γ ⊢[PRAAx] initialColumns P h)
    (valid : Γ ⊢[PRAAx] selectionIn P h m) : Γ ⊢[PRAAx] le h m := by
  ipra_cases (lt_or_le m h) as [hm,ok] with [p,valid]
  · exact .botE _ (lt_irrefl m _ (lt_congr (initial_at P h m p hm) (.eqRefl _) (selection_in_at valid hm)))
  · exact ok

/-- Choosing the initial columns of the left factor gives its leading minor. -/
theorem selected_initial (A b N s : PTm n) (p : Γ ⊢[PRAAx] initialColumns (digitRows b N s) N) :
    Γ ⊢[PRAAx] scalarDet (selectedColumns A b N s) N ≐ scalarDet A N := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [p] using [subst_initialColumns,subst_digitRows,subst_selectedColumns,
    subst_valueEqual,subst_cell]
  ipra_scope [i,j] sh Δ shifting [A,b,N,s]
  have d := (digit_rows_at b' s' hj).eqSymm.eqTrans (initial_at _ _ _ p hj)
  exact value_equal_of_code ((selected_columns_lookup A' b' N' s' i j hi hj).eqTrans
    (cell_congr (.eqRefl _) (.eqRefl _) d))

/-- Choosing the initial rows of the right factor gives its leading minor. -/
theorem minor_initial (B P N : PTm n) (p : Γ ⊢[PRAAx] initialColumns P N) :
    Γ ⊢[PRAAx] scalarDet (rowMinor B P N) N ≐ scalarDet B N := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [p] using [subst_initialColumns,subst_rowMinor,subst_valueEqual,subst_cell]
  ipra_scope [i,j] sh Δ shifting [B,P]
  have e := (row_minor_at B' P' hi hj).eqTrans
    (recode_congr (cell_congr (.eqRefl _) (initial_at _ _ _ p hi) (.eqRefl _)))
  exact equal_values_of_recode_equal _ _ ((recode_congr e).eqTrans (recode_eq _ (recode_canonical _)))

#print axioms initial_at
#print axioms initial_bound
#print axioms selected_initial
#print axioms minor_initial

end LeanProofs.IPRA.Analysis.GaussianInitialMinor
