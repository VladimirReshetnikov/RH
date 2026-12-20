import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyModel

/-! The changed derivative estimate only needs weighted errors at the original precision. The projection and power replay use the increased precision. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include hp hI hs perm lim hb ok hi fits

theorem weighted_derivative_estimate (v S V r w : PTm 1) (A : PTm 2) (s U : PTm 1) (G : PTm 2)
    (hq : nonzero (entry (a.changedRow A s (traceHeightSum V r r) U G) i) ∈ theory M x)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let R := a.changedRow A s d U G
      let K := fillingMatrix A s d
      let F := jetFunctional d U G
      let J := commonWidth A s d a.fullWords
      let u := a.shift D I d w
      let H := rowOrder a.p u (clearRow R a.words) i
      let P := H + v
      ∀ l : PTm 1, lt l a.degree ∈ theory M x →
        let t := a.liftedSchur R (a.projectedLift P b l) (var 0)
        dvd (pw a.p (succ H)) (pw a.p u * zabs t) ∉ theory M x →
          ∃ Z : PTm 3, a.weightedAccuracy (theory M x) H P b l S V r K Z F J (pw a.p u) ∧
            a.poweredAction D I (theory M x) b S V r P F Z J) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees
      (entry (a.changedRow A s d U G) i) ∈ theory M x := by
  let d := traceHeightSum V r r
  let R := a.changedRow A s d U G
  refine a.projected_precision_estimate hp D I C hI hs perm lim b hb ok R i hi fits hq
    v S V r w layout ?_
  intro d' u H P l hl t survives
  obtain ⟨Z,cols,terms⟩ := cmp l hl survives
  let F := jetFunctional d U G
  let K := fillingMatrix A s d
  let J := commonWidth A s d a.fullWords
  refine ⟨applyRows F Z J,?_,?_⟩
  · intro j hj live degree
    rw [apply_rows_at,slot_inst]
    exact a.powered_replay D I P _ hp hs.1 (terms j hj live degree)
  · have err := a.weight_errors H P b l S V r K Z F J (pw a.p u) cols
    exact of_derivation (ipra_uses [hp, err]) (a.approximate_jet_match b S V r K Z J H (pw a.p u)
      (a.projectedLift P b l) (var 0) F Prf.hyp0 Prf.hyp1)

#print axioms weighted_derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
