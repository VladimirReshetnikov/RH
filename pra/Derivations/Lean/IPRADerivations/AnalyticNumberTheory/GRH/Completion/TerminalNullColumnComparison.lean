import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnJet

/-! Specialize the local comparison to the direction filling. It now
asks only for the expansion of the series terms and one cross product
congruence. The degree and digit estimates are consequences of the layout. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalRateAccount (item)
open Primes (prime)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (coordinates)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def columnComparison (D I : PTm 1) (Ω : Set (Fm PTm 1)) (N S V r H W z : PTm 1) : Prop :=
  ∃ G : PTm 2,
    (∀ j : PTm 1, lt j (slotTerms N S V r) ∈ Ω →
      a.replayedCoefficient D I Ω H (inst2 G j (var 0))) ∧
    matchesJet a.p H W z (slotJet a.Q N S V r G) ∈ Ω

theorem of_column_comparison (D I N S V r H W z : PTm 1)
    (hp : prime a.p ∈ theory M x) (layout : slotLayout a.Q N S V r ∈ theory M x)
    (cmp : a.columnComparison D I (theory M x) N S V r H W z) :
    let d := traceHeightSum V r r
    a.replayedJet D I (theory M x) H d (slotCost a.p a.Q N d) W z := by
  intro d
  obtain ⟨G,terms,eq⟩ := cmp
  let F := slotFilling N S V r
  let U := slotCount a.Q N
  let L := slotDigits a.p d
  have use := ipra_uses [hp, layout]
  refine ⟨TerminalJetDivisibility.exponents d U,G,coordinates false F r d,U,traceHeightSum F r r,L,slotTerms N S V r,var 0,
    ?_,?_,?_,?_,terms,eq⟩
  · exact of_derivation use (le_congr (slot_boxes N S V r) (.eqRefl _) (le_refl _))
  · rw [slot_inst]
    exact of_derivation use (le_refl _)
  · exact of_derivation use (lt_congr (slot_boxes N S V r).eqSymm (.eqRefl _) (slot_small a.p d (item use 0)))
  · exact of_derivation use (slot_homogeneous a.Q N S V r (item use 1))

#print axioms of_column_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
