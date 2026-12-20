import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridWeighted

/-! A sufficient test for the derivative bound, with arbitrary working
width. Use the same vector matrix for all coordinates. One adaptive
evaluation per coordinate pays for coefficient comparison. The row
tests still concern only the supported indices of the specified degree. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open FamilyNetwork
open VectorJet (project)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include hp hI hs perm lim hb ok hi fits

theorem derivative_estimate (S V r w : PTm 1) (A : PTm 2) (s U : PTm 1) (G : PTm 2)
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
      let k := succ H + guardDigits a.p F J
      let P := H + depth k J zero
      ∃ B : PTm 3, tests a (theory M x) k P b S V r A s B J (pw a.p u) ∧
        VectorJet.rows a (theory M x) b S V r F B J) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees
      (entry (a.changedRow A s d U G) i) ∈ theory M x := by
  let d := traceHeightSum V r r
  let R := a.changedRow A s d U G
  let F := jetFunctional d U G
  let h := rowOrder a.p (a.shift D I d w) (clearRow R a.words) i
  obtain ⟨B,cols,prices⟩ := cmp
  refine a.projected_precision_estimate hp D I C hI hs perm lim b hb ok R i hi fits hq
    (depth (succ h + guardDigits a.p F J) J zero) S V r w layout ?_
  intro _ u H P l hl _ _
  let Z := project B l
  have terms := a.action_of_prices D I b S V r P F Z J hp
    (VectorJet.row_prices a b l S V r F B J hp hl prices)
  have limit : le (depth (succ H + guardDigits a.p F J) J zero) (succ P) ∈ theory M x :=
    of_derivation .nil (le_trans (le_add_left _ _) (le_succ_self _))
  have bound := weighted a hp ok H P b l S V r hl A s B F J _ limit cols
  exact a.precision_of_wide_columns D I b S V r H P l (pw a.p u) A s d U G J Z hp hs.1 wide terms bound

#print axioms derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
