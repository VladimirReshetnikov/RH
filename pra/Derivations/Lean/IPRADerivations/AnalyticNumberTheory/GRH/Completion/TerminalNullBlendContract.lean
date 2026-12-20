import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendSample

/-! Contract sampled columns against the same filling matrix at any point of an arithmetic model. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr)
open RationalFiniteFubini (column)
open GaussianRationalFubini (row_entry column_entry)
open TerminalJetChain (first second first_at second_at)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)

variable {M : PRAModel} {x : M.V}

theorem sample_weights (A K : PTm 3) (R : PTm 2) (j t N : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      (inst3 A t i (var 0) ≐ inst2 R i (var 0)) ∈ theory M x) :
    (RationalFiniteFubini.row (second (test K j) A) t N (var 0) ≐
      column (first R K) j N (var 0)) ∈ theory M x := by
  refine sum_in_model _ _ _ _ _ ?_
  intro i hi
  refine of_derivation (ipra_uses [h i hi]) ?_
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm)
  rw [second_at,test_at,slot_inst,first_at]
  exact multiply_congr Prf.hyp0 (.eqRefl _)

theorem column_match (B A K : PTm 3) (W V : PTm 2) (L j N H : PTm 1)
    (h : ∀ t : PTm 1, lt t L ∈ theory M x →
      (RationalFiniteFubini.row (second V (alongColumn B j)) t N (var 0) ≐
        RationalFiniteFubini.row (second (test K j) A) t H (var 0)) ∈ theory M x) :
    (column (first V (matrix B W L)) j N (var 0) ≐
      column (first (averaged A W L) K) j H (var 0)) ∈ theory M x := by
  refine of_derivation (ipra_uses [match_rows W _ _ _ _ L N H _ h]) ?_
  have e := column_exchange (Γ := []) B W V L j N (var 0)
  have f := weights_exchange (Γ := []) A K W L j H (var 0)
  simp only [slot_inst] at e f
  exact e.wk.eqTrans (Prf.hyp0.eqTrans f.wk.eqSymm)

#print axioms sample_weights
#print axioms column_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
