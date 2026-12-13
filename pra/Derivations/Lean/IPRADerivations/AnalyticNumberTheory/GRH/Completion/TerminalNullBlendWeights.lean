import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendExchange

/-! Exchange the sum over retained words with the weighted sum of right evaluations. -/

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
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at fubini)
open TerminalJetChain (tensor row_value column_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def averaged (A : PTm 3) (W : PTm 2) (L : PTm 1) : PTm 2 :=
  column (first W A) (var 0) (inst1 L (var 1)) (var 1)

def test (K : PTm 3) (j : PTm 1) : PTm 2 :=
  inst3 K (var 0) (inst1 j (var 1)) (var 1)

theorem averaged_at (A : PTm 3) (W : PTm 2) (L : PTm 1) (i x : PTm n) :
    inst2 (averaged A W L) i x = column (first W A) i (inst1 L x) x := by
  simp only [averaged,inst2,subst_column,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem test_at (K : PTm 3) (j : PTm 1) (i x : PTm n) :
    inst2 (test K j) i x = inst3 K i (inst1 j x) x := by
  simp only [test,inst2,subst_inst3,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem weights_exchange (A K : PTm 3) (W : PTm 2) (L j : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] column (first (averaged A W L) K) (inst1 j x) N x ≐
      rowFirst (TerminalJetChain.tensor W (test K j) A) (inst1 L x) N x := by
  refine Prf.eqTrans ?_ (RationalFiniteFubini.fubini _ _ _ _).eqSymm
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ?_
  rw [first_at,averaged_at]
  refine (multiply_commutative _ _).eqTrans (Prf.eqTrans ?_
    ((column_sum_at _ _ _ _).eqTrans (TerminalJetChain.column_value _ _ _ _ _ _)).eqSymm)
  rw [test_at]
  exact .eqRefl _

#print axioms averaged_at
#print axioms test_at
#print axioms weights_exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
