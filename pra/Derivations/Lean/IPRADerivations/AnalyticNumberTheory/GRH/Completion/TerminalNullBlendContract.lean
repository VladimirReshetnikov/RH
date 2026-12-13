import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendSample

/-! Contract sampled columns against the same filling matrix in every generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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

theorem sample_weights (g : Generated M x) (A K : PTm 3) (R : PTm 2) (j t N : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      (inst3 A t i (var 0) ≐ inst2 R i (var 0)) ∈ theory M x) :
    (RationalFiniteFubini.row (second (test K j) A) t N (var 0) ≐
      column (first R K) j N (var 0)) ∈ theory M x := by
  refine sum_in_model g _ _ _ _ _ ?_
  intro i hi
  have ctx := prepend (h i hi) (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) ctx
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm)
  rw [second_at,test_at,slot_inst,first_at]
  exact multiply_congr (item ctx 0) (.eqRefl _)

theorem column_match (g : Generated M x) (B A K : PTm 3) (W V : PTm 2) (L j N H : PTm 1)
    (h : ∀ t : PTm 1, lt t L ∈ theory M x →
      (RationalFiniteFubini.row (second V (alongColumn B j)) t N (var 0) ≐
        RationalFiniteFubini.row (second (test K j) A) t H (var 0)) ∈ theory M x) :
    (column (first V (matrix B W L)) j N (var 0) ≐
      column (first (averaged A W L) K) j H (var 0)) ∈ theory M x := by
  have ctx := prepend (match_rows g W _ _ _ _ L N H _ h) (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) ctx
  have e := column_exchange (Γ := []) B W V L j N (var 0)
  have f := weights_exchange (Γ := []) A K W L j H (var 0)
  simp only [slot_inst] at e f
  exact e.wk.eqTrans ((item ctx 0).eqTrans f.wk.eqSymm)

#print axioms sample_weights
#print axioms column_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
