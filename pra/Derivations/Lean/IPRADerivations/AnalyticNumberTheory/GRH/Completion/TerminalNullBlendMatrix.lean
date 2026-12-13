import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendBody

/-! Combine the substitution matrices pointwise using a common list of rational weights. -/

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

def value (B : PTm 3) (i j t x : PTm n) := inst3 B i j (pairT t x)
ipra_subst value [subst_inst3]

def coeff (W : PTm 2) (t x : PTm n) := inst2 W t x
ipra_subst coeff [subst_inst2]

def datum (i j x : PTm n) := pairT (pairT i j) x
ipra_subst datum

def cell (B : PTm 3) (W : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let x := sndT (var 1)
  multiply (coeff W (var 0) x) (value B (fstT u) (sndT u) (var 0) x)

def matrix (B : PTm 3) (W : PTm 2) (L : PTm 1) : PTm 3 :=
  sum (cell B W) (inst1 L (var 2)) (datum (var 0) (var 1) (var 2))

theorem cell_at (B : PTm 3) (W : PTm 2) (i j t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (cell B W) t (datum i j x) ≐
      multiply (coeff W t x) (value B i j t x) := by
  ipra_eval [cell,datum,subst_multiply,subst_coeff,subst_value]

theorem matrix_at (B : PTm 3) (W : PTm 2) (L : PTm 1) (i j x : PTm n) :
    inst3 (matrix B W L) i j x = sum (cell B W) (inst1 L x) (datum i j x) := by
  simp only [inst3,matrix,subst_sum,subst_inst1,subst_datum,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

#print axioms cell_at
#print axioms matrix_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
