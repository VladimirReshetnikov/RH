import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionComparison

/-! Only the proof of integrality uses the replay precision. The jet
and the valuation bound both use the original detecting order. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf rowDenominator)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalModelNumerals (Generated)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (coordinates)
open TerminalJetExponential (scales)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem precision_jet
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (R i N S V r w K W : PTm 1) (t : ZT 1)
    (hq : nonzero (entry R i) ∈ theory M x) (den : (denominatorOf (entry R i) ≐ W) ∈ theory M x)
    (layout : slotLayout a.Q N S V r ∈ theory M x)
    (live : let u := a.shift D I (traceHeightSum V r r) w
      dvd (pw a.p (succ (rowOrder a.p u R i))) (pw a.p u * zabs t) ∉ theory M x)
    (cmp : let u := a.shift D I (traceHeightSum V r r) w
      a.precisionComparison D I (theory M x) N S V r (rowOrder a.p u R i) K (pw a.p u) W t) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q N d) w a.fees (entry R i) ∈ theory M x := by
  intro d
  let u := a.shift D I d w
  let H := rowOrder a.p u R i
  let F := slotFilling N S V r
  let U := slotCount a.Q N
  let L := slotDigits a.p d
  obtain ⟨G,z,terms,seen,eq⟩ := a.precision_terms D I N S V r H K (pw a.p u) W t hp layout live cmp
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend hp (prepend layout nil)
  have ctx := prepend den (prepend eq nil)
  have matchAt := close (maximal M x) ctx (change_multiplier a.p H (denominatorOf (entry R i)) W z
    (slotJet a.Q N S V r G) (item ctx 0) (item ctx 1))
  have int := a.replayed_terms g hp D I C hI hs perm lim K G (slotTerms N S V r) (var 0) terms
  refine a.of_rational_jet hp D I C d w hs perm lim (entry R i) _ z hq seen
    (TerminalJetDivisibility.exponents d U) G (coordinates false F r d) U (traceHeightSum F r r) L (slotTerms N S V r)
    (var 0) ?_ ?_ ?_ ?_ int matchAt
  · exact close (maximal M x) use (le_congr (slot_boxes N S V r) (.eqRefl _) (le_refl _))
  · rw [slot_inst]
    exact close (maximal M x) use (le_refl _)
  · exact close (maximal M x) use
      (lt_congr (slot_boxes N S V r).eqSymm (.eqRefl _) (slot_small a.p d (item use 0)))
  · exact close (maximal M x) use (slot_homogeneous a.Q N S V r (item use 1))

#print axioms precision_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
