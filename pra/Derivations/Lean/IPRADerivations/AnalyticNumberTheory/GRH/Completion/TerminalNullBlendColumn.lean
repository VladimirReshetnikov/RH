import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendTables

/-! Match each sampled column with the retained expansion before taking the weighted sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalFiniteFubini (column)
open TerminalJetChain (first)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open TerminalModelNumerals (Generated)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open MinorSource (table context weights family width sites targets addressed)
open MinorAxis (setup)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open ImageReadout (inputs scales)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem column_identity (g : Generated M x) (T G C m b L j : PTm 1) (Z W : PTm 2)
    (ok : a.valid (theory M x)) (shape : setup T a.records a.Q ∈ theory M x)
    (addr : addressed T a.records a.Q G C m b ∈ theory M x) :
    let S := sites T a.records a.Q
    let V := targets T a.records a.Q
    let r := width a.records a.Q
    let d := traceHeightSum V r r
    let A := inputs (family T a.records a.Q)
    let B := sampled T a.records a.Q G C m b d Z
    let R := averaged (retained T a.records a.Q Z) W L
    (column (first (slotScalar b S V r) (matrix B W L)) j (slotTerms b S V r) (var 0) ≐
      column (first R (fillingMatrix A r d)) j a.fullWords (var 0)) ∈ theory M x := by
  intro S V r d A B R
  refine column_match _ _ _ _ _ _ _ _ _ ?_
  intro t _ht
  let z := inst2 Z t (var 0 : PTm 1)
  let Y := table T a.records z a.Q
  have h := sample_column (M := M) (x := x) B (MonomialValue.matrix Y G C m a.Q b d)
    (slotScalar b S V r) j t (slotTerms b S V r) (fun i _ =>
      of_derivation .nil
        (sampled_at T a.records a.Q G C m b d Z i j t))
  have f := sample_weights (M := M) (x := x) (retained T a.records a.Q Z) (fillingMatrix A r d)
    (scales weights (context T a.records z a.Q)) j t a.fullWords (fun v _ =>
      of_derivation .nil
        (retained_weight T a.records a.Q Z t v))
  have ctx := ipra_uses [h, f, shape, addr, MinorSite.valid_in_model a g ok]
  refine of_derivation ctx ?_
  refine (item ctx 0).eqTrans (Prf.eqTrans ?_ (item ctx 1).eqSymm)
  refine (MonomialValue.matrix_column Y G C m a.Q b S V r j).eqTrans ?_
  exact ImageReadout.network_column T a.records z Y G C m a.Q b S V r j
    (item ctx 2) (item ctx 4) (MinorSource.addressed_samples T a.records z a.Q G C m b _
      (item ctx 2) (item ctx 3))

#print axioms column_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
