import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMatrix

/-! Fix one matrix index and sum over the sample parameter in the remaining entry. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open GaussianRationalFubini (row_entry column_entry rowBody columnBody)
open TerminalJetChain (first second first_at second_at sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def alongColumn (B : PTm 3) (j : PTm 1) : PTm 3 :=
  value B (var 1) (inst1 j (var 2)) (var 0) (var 2)

def alongRow (B : PTm 3) (i : PTm 1) : PTm 3 :=
  value B (inst1 i (var 2)) (var 1) (var 0) (var 2)

theorem along_column_at (B : PTm 3) (j : PTm 1) (t i x : PTm n) :
    inst3 (alongColumn B j) t i x = value B i (inst1 j x) t x := by
  simp only [inst3,alongColumn,subst_value,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem along_row_at (B : PTm 3) (i : PTm 1) (t j x : PTm n) :
    inst3 (alongRow B i) t j x = value B (inst1 i x) j t x := by
  simp only [inst3,alongRow,subst_value,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem column_entry_sum (B : PTm 3) (W : PTm 2) (L j : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] column (first W (alongColumn B j)) i (inst1 L x) x ≐
      inst3 (matrix B W L) i (inst1 j x) x := by
  rw [matrix_at]
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_pairT,subst_datum,subst_inst1]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ?_
  rw [first_at,along_column_at]
  exact (cell_at _ _ _ _ _ _).eqSymm

theorem row_entry_sum (B : PTm 3) (W : PTm 2) (L i : PTm 1) (j x : PTm n) :
    Γ ⊢[PRAAx] column (first W (alongRow B i)) j (inst1 L x) x ≐
      inst3 (matrix B W L) (inst1 i x) j x := by
  rw [matrix_at]
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_pairT,subst_datum,subst_inst1]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ?_
  rw [first_at,along_row_at]
  exact (cell_at _ _ _ _ _ _).eqSymm

#print axioms along_column_at
#print axioms along_row_at
#print axioms column_entry_sum
#print axioms row_entry_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
