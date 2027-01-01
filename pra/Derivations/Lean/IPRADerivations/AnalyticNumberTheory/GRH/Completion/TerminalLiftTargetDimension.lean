import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPairedBranch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTargetInterval

/-! # A lower bound on the computed number of target coordinates

The marking certificate found by the bounded search spans the
independent evaluations coming from the midpoint row gap. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 60000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalRateDiagramRows (rowData)
open TerminalReferenceGram (count)

theorem target_dimension {M : PRAModel} {z : M.V} (s : Inputs) (x t : PTm 1)
    (gen : Generated M z)
    (srcF : source s.leftModulus s.twist ∈ theory M z)
    (srcG : source s.rightModulus s.twist ∈ theory M z)
    (large : le (cutoffWithPlaces s t) x ∈ theory M z)
    (hm : le (num 4) (nearRank x) ∈ theory M z) :
    let m := nearRank x
    let r := auxiliaryRank x
    le (pw two (two*m*r*(m*r)*fullCount s.leftModulus x))
      (count (pairedTarget s x t) (slots s x t)) ∈ theory M z := by
  intro m r
  let i := midOffset m r
  let j := monus m one
  have bounds := ipra_fact [srcF,srcG,large,hm] => target_interval s x t srcF srcG large hm
  obtain ⟨width,upper⟩ := mem_and_iff.mp bounds
  obtain ⟨hi,span⟩ := mem_and_iff.mp upper
  obtain ⟨head,rest⟩ := mem_and_iff.mp span
  obtain ⟨room,last⟩ := mem_and_iff.mp rest
  obtain ⟨hp,cert⟩ := mem_and_iff.mp (of_derivation (M := M) (x := z) .nil (target_search s x t).andE₂)
  have fit := of_derivation (M := M) (x := z) .nil (Common.le_pred_of_lt (last_room s x t))
  refine GaussianFillingBinary.dimension_of_interval (u := lowerProgram)
    (rowData s x t j) gen fit width hi head room ?_ hp cert
  intro p high
  have rows := ipra_fact [srcF,srcG,large,high] => target_interval_at s x t srcF srcG large high i
  refine ⟨ipra_fact [rows] => rows.andE₁, ?_, ?_⟩
  · ipra_derive [rows]
    exact le_congr rows.andE₂.andE₁.eqSymm (.eqRefl _) (le_refl _)
  · ipra_derive [rows,last]
    exact le_congr (.eqRefl _) rows.andE₂.andE₂.eqSymm last

#print axioms target_dimension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
