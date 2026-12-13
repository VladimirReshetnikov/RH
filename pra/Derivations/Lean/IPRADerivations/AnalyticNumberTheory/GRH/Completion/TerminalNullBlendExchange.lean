import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendSlices

/-! Use the same finite contraction before either the slot column or the source row. -/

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

theorem column_exchange (B : PTm 3) (W A : PTm 2) (L j : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] column (first A (matrix B W L)) (inst1 j x) N x ≐
      rowFirst (TerminalJetChain.tensor W A (alongColumn B j)) (inst1 L x) N x := by
  refine Prf.eqTrans ?_ (RationalFiniteFubini.fubini _ _ _ _).eqSymm
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ?_
  rw [first_at]
  refine Prf.eqTrans ?_ ((column_sum_at _ _ _ _).eqTrans (TerminalJetChain.column_value _ _ _ _ _ _)).eqSymm
  exact multiply_congr (.eqRefl _) (column_entry_sum _ _ _ _ _ _).eqSymm

theorem row_exchange (B : PTm 3) (W F : PTm 2) (L i : PTm 1) (J x : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row (second F (matrix B W L)) (inst1 i x) J x ≐
      rowFirst (TerminalJetChain.tensor W F (alongRow B i)) (inst1 L x) J x := by
  refine Prf.eqTrans ?_ (RationalFiniteFubini.fubini _ _ _ _).eqSymm
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ?_
  rw [second_at]
  refine (multiply_commutative _ _).eqTrans (Prf.eqTrans ?_
    ((column_sum_at _ _ _ _).eqTrans (TerminalJetChain.column_value _ _ _ _ _ _)).eqSymm)
  exact multiply_congr (.eqRefl _) (row_entry_sum _ _ _ _ _ _).eqSymm

#print axioms column_exchange
#print axioms row_exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
