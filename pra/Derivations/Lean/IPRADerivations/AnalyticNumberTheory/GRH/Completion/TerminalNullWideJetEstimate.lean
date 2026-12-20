import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetPairing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetMatch

/-! Keep the original detected row, use any larger working width for the ordinary comparison and its precision loss. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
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
open RationalSupMetric (rowDenominator)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- Both direct and vector comparisons use the same matrix pairing at the chosen width. -/
theorem precision_of_wide_columns (D I b S V r H P l c : PTm 1) (A : PTm 2) (s d U : PTm 1)
    (G : PTm 2) (J : PTm 1) (Z : PTm 3) (hp : prime a.p ∈ theory M x)
    (hD : le one D ∈ theory M x) (wide : le (commonWidth A s d a.fullWords) J ∈ theory M x)
    (terms : a.ordinaryAction D I (theory M x) b S V r P (jetFunctional d U G) Z J)
    (bound : a.weightedAccuracy (theory M x) H P b l S V r (fillingMatrix A s d)
      (dividedMatrix a.Q b V r Z) (jetFunctional d U G) J c) :
    let R := a.changedRow A s d U G
    a.precisionComparison D I (theory M x) b S V r H P c (rowDenominator R a.words)
      (a.liftedSchur R (a.projectedLift P b l) (var 0)) := by
  intro R
  let F := jetFunctional d U G
  let K := fillingMatrix A s d
  let Y := dividedMatrix a.Q b V r Z
  refine ⟨applyRows F Y J,?_,?_⟩
  · intro j hj live degree
    rw [apply_rows_at,slot_inst]
    have act := a.ordinary_to_powered D I b S V r P F Z J terms
    exact a.powered_replay D I P _ hp hD (act j hj live degree)
  · have err := a.weight_errors H P b l S V r K Y F J c bound
    have eq := a.wider_pairing A s d U G J wide (a.projectedLift P b l) (var 0)
    exact of_derivation (ipra_uses [hp, eq, err]) (a.paired_jet_match b S V r K Y J H c
      (a.projectedLift P b l) (var 0) F Prf.hyp0 R Prf.hyp1 Prf.hyp2)

variable (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include hp hI hs perm lim hb ok hi fits

theorem wider_derivative_estimate (S V r w : PTm 1) (A : PTm 2) (s U : PTm 1) (G : PTm 2)
    (hq : nonzero (entry (a.changedRow A s (traceHeightSum V r r) U G) i) ∈ theory M x)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (J : PTm 1)
    (wide : le (commonWidth A s (traceHeightSum V r r) a.fullWords) J ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let R := a.changedRow A s d U G
      let F := jetFunctional d U G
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
  let d := traceHeightSum V r r
  let R := a.changedRow A s d U G
  let F := jetFunctional d U G
  let K := fillingMatrix A s d
  refine a.projected_precision_estimate hp D I C hI hs perm lim b hb ok R i hi fits hq
    (guardDigits a.p F J) S V r w layout ?_
  intro d' u H P l hl t survives
  obtain ⟨Z,cols,terms⟩ := cmp l hl survives
  let Y := dividedMatrix a.Q b V r Z
  have ret := a.ordinary_to_retained P b l S V r A s Z J _ cols
  have acc := a.accuracy_of_retained hp ok P b l S V r hl A s Y J _ ret
  have bound := a.sufficient_precision hp H b l S V r K Y F J _ acc
  exact a.precision_of_wide_columns D I b S V r H P l (pw a.p u) A s d U G J Z hp hs.1 wide terms bound

#print axioms precision_of_wide_columns
#print axioms wider_derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
