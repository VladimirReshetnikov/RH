import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendExchange

/-! Read either contraction of a fixed sample through the original matrix at that sample. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalFiniteFubini (column)
open GaussianRationalFubini (row_entry column_entry)
open TerminalJetChain (first second first_at second_at)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)

variable {M : PRAModel} {x : M.V}

theorem sample_column (B K : PTm 3) (A : PTm 2) (j t N : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      (value B i j t (var 0) ≐ inst3 K i j (var 0)) ∈ theory M x) :
    (RationalFiniteFubini.row (second A (alongColumn B j)) t N (var 0) ≐
      column (first A K) j N (var 0)) ∈ theory M x := by
  refine sum_in_model _ _ _ _ _ ?_
  intro i hi
  refine of_derivation (ipra_uses [h i hi]) ?_
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm)
  rw [second_at,along_column_at,slot_inst,first_at]
  exact (multiply_commutative _ _).eqTrans (multiply_congr (.eqRefl _) Prf.hyp0)

theorem sample_row (B K : PTm 3) (F : PTm 2) (i t J : PTm 1)
    (h : ∀ j : PTm 1, lt j J ∈ theory M x →
      (value B i j t (var 0) ≐ inst3 K i j (var 0)) ∈ theory M x) :
    (RationalFiniteFubini.row (second F (alongRow B i)) t J (var 0) ≐
      RationalFiniteFubini.row (second F K) i J (var 0)) ∈ theory M x := by
  refine sum_in_model _ _ _ _ _ ?_
  intro j hj
  refine of_derivation (ipra_uses [h j hj]) ?_
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_entry _ _ _ _).eqSymm)
  rw [second_at,along_row_at,slot_inst,second_at]
  exact multiply_congr Prf.hyp0 (.eqRefl _)

#print axioms sample_column
#print axioms sample_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
