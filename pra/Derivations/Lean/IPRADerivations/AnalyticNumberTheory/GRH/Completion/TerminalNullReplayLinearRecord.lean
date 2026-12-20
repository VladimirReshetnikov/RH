import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardSparse

/-! Derive the cleared estimate from local interpolation, a charge bound and uniform sparse row vanishing. -/

set_option autoImplicit false
set_option maxHeartbeats 1970000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (records sites targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open SourceEvaluation (fillings extent)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits

theorem record_estimate (E V G Z w : PTm 1) (L : PTm 2)
    (shape : setup (records a.records E V G Z a.m a.Q b) a.records a.Q ∈ theory M x) :
    let T := records a.records E V G Z a.m a.Q b
    let S := sites T a.records a.Q
    let Y := targets T a.records a.Q
    let r := width a.records a.Q
    let d := traceHeightSum Y r r
    let A := fillings T a.records a.Q
    let U := volume a.Q b a.m
    let R := a.changedRow A r d U L
    let F := jetFunctional d U L
    let u := a.shift D I d w
    let H := rowOrder a.p u (clearRow R a.words) i
    let J := gridWidth a b T d
    let P := H + VectorGrid.depth (succ H + guardDigits a.p F J) J zero
    nonzero (entry R i) ∈ theory M x →
    (∃ W X : PTm 1, le (MinorBudget.total MinorBudget.chargeBody a.records W V a.Q) u ∈ theory M x ∧
      localAgreement a (theory M x) P b T X d ∧
      commonTest a (theory M x) (succ P) (network a (succ P) W b X) U b S Y r J F) →
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro T S Y r d A U R F u H J P hq tests
  obtain ⟨W,X,paid,interp,test⟩ := tests
  have layout := of_derivation (ipra_uses [shape])
    (ReplaySource.stacked_layout a.records E V G Z a.m a.Q b Prf.hyp0)
  have room := of_derivation (M := M) (x := x) .nil (grid_room a b T d)
  have wide : le (extent a T d) J ∈ theory M x := of_derivation .nil (le_add_right _ _)
  refine VectorGrid.derivative_estimate a hp D I C hI hs perm lim b hb ok i hi fits
    S Y r w A r U L hq layout J wide ?_
  exact paired_tests a g H P W b X E V G Z u J F hp hb ok shape paid
    (of_derivation .nil (le_refl P)) wide room
    (agreement_of_local a g P b E V G Z X d hp ok shape interp)
    (test_at_of_common a H (succ P) _ U b S Y r J F hp room
      (of_derivation .nil (le_succ_self P)) test)

#print axioms record_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
