import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealReplay

/-! A polynomial comparison using the full Gaussian filling jet only
needs to realize the series coefficients on its support. Every such
index has decoded degree equal to the original number of boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalGaussianEmbedding (scalarZero)
open GaussianRationalHorner (qzero)
open TerminalJetDivisibility (coefficient)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (filling_degree)
open TerminalFillingSupportTrace (coefficientSupported)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem supported_slot_degree (N S V r j : PTm 1)
    (layout : slotLayout a.Q N S V r ∈ theory M x)
    (live : (coefficient (slotFilling N S V r) r (traceHeightSum V r r) j ≐ qzero) ∉ theory M x) :
    let d := traceHeightSum V r r
    let U := slotCount a.Q N
    (totalDegree (degreeCounts (succ d) j U) U ≐ d) ∈ theory M x := by
  intro d U
  let F := slotFilling N S V r
  have support : coefficientSupported F (succ d) r j ∈ theory M x := live
  have use := prepend layout (prepend support (by simp [Uses] : Uses (theory M x) []))
  apply close (maximal M x) use
  have labels := slot_labels a.Q N S V r (item use 0)
  have boxes := slot_boxes (Γ := [slotLayout a.Q N S V r,coefficientSupported F (succ d) r j]) N S V r
  have radix := le_congr (.eqRefl _) boxes (le_refl _)
  exact (filling_degree F r j U d (item use 1) labels radix).eqTrans boxes

theorem column_comparison_of_gaussian (D I N S V r H W z : PTm 1) (G : PTm 2)
    (layout : slotLayout a.Q N S V r ∈ theory M x)
    (terms :
      let d := traceHeightSum V r r
      let U := slotCount a.Q N
      ∀ j : PTm 1, lt j (slotTerms N S V r) ∈ theory M x →
        (coefficient (slotFilling N S V r) r d j ≐ qzero) ∉ theory M x →
        (totalDegree (degreeCounts (succ d) j U) U ≐ d) ∈ theory M x →
        a.replayedCoefficient D I (theory M x) H (inst2 G j (var 0)))
    (eq : matchesJet a.p H W z (fstT (gaussianSlotJet a.Q N S V r G)) ∈ theory M x) :
    a.columnComparison D I (theory M x) N S V r H W z := by
  refine ⟨slotSeries N S V r G,?_,?_⟩
  · intro j hj
    rw [slot_series_at]
    exact a.replayed_supported D I H _ _ (fun live =>
      terms j hj live (a.supported_slot_degree N S V r j layout live))
  · have use := prepend eq (by simp [Uses] : Uses (theory M x) [])
    exact close (maximal M x) use (slot_match a.p H W z a.Q N S V r G (item use 0))

#print axioms supported_slot_degree
#print axioms column_comparison_of_gaussian

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
