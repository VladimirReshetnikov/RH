import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionOrdinary

/-! A single ordinary substitution suffices for the retained coefficient and derivative comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits

theorem ordinary_derivative_estimate (S V r w : PTm 1) (A : PTm 2) (s U : PTm 1) (G : PTm 2)
    (hq : nonzero (entry (a.changedRow A s (traceHeightSum V r r) U G) i) ∈ theory M x)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let R := a.changedRow A s d U G
      let F := jetFunctional d U G
      let J := commonWidth A s d a.fullWords
      let u := a.shift D I d w
      let H := rowOrder a.p u (clearRow R a.words) i
      let P := H + guardDigits a.p F J
      ∀ l : PTm 1, lt l a.degree ∈ theory M x →
        let t := a.liftedSchur R (a.projectedLift P b l) (var 0)
        dvd (pw a.p (succ H)) (pw a.p u * zabs t) ∉ theory M x →
          ∃ Z : PTm 3, a.ordinaryAccuracy (theory M x) P b l S V r A s Z J (pw a.p u) ∧
            a.ordinaryAction D I (theory M x) b S V r P F Z J) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees
      (entry (a.changedRow A s d U G) i) ∈ theory M x := by
  refine a.retained_derivative_estimate g hp D I C hI hs perm lim b hb ok i hi fits
    S V r w A s U G hq layout ?_
  intro d R F J u H P l hl t live
  obtain ⟨Z,cmpZ,terms⟩ := cmp l hl live
  exact ⟨dividedMatrix a.Q b V r Z,a.ordinary_to_retained P b l S V r A s Z J _ cmpZ,
    a.ordinary_to_powered D I b S V r P F Z J terms⟩

#print axioms ordinary_derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
