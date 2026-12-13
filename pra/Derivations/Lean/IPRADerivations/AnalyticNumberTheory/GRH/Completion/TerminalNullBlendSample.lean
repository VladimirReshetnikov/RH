import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendExchange

/-! Read either contraction of a fixed sample through the original matrix at that sample. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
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
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem sample_column (g : Generated M x) (B K : PTm 3) (A : PTm 2) (j t N : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      (value B i j t (var 0) ≐ inst3 K i j (var 0)) ∈ theory M x) :
    (RationalFiniteFubini.row (second A (alongColumn B j)) t N (var 0) ≐
      column (first A K) j N (var 0)) ∈ theory M x := by
  refine sum_in_model g _ _ _ _ _ ?_
  intro i hi
  have ctx := prepend (h i hi) (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) ctx
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm)
  rw [second_at,along_column_at,slot_inst,first_at]
  exact (multiply_commutative _ _).eqTrans (multiply_congr (.eqRefl _) (item ctx 0))

theorem sample_row (g : Generated M x) (B K : PTm 3) (F : PTm 2) (i t J : PTm 1)
    (h : ∀ j : PTm 1, lt j J ∈ theory M x →
      (value B i j t (var 0) ≐ inst3 K i j (var 0)) ∈ theory M x) :
    (RationalFiniteFubini.row (second F (alongRow B i)) t J (var 0) ≐
      RationalFiniteFubini.row (second F K) i J (var 0)) ∈ theory M x := by
  refine sum_in_model g _ _ _ _ _ ?_
  intro j hj
  have ctx := prepend (h j hj) (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) ctx
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_entry _ _ _ _).eqSymm)
  rw [second_at,along_row_at,slot_inst,second_at]
  exact multiply_congr (item ctx 0) (.eqRefl _)

#print axioms sample_column
#print axioms sample_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
