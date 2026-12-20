import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendLive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendEstimate

/-! Use the computed weighted grid to remove the retained-word congruence from the derivative test. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open MinorSource (family width)
open MinorAxis (setup)
open ImageReadout (inputs)
open MinorSubst (volume directionKernel subst_directionKernel pullbackEntry subst_pullbackEntry
  pullbackTerms pullback_terms_at sourcePullback direction_row_jet)
open MinorSource (records)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalPrimeValuation (nonzero)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem grid_derivative_estimate (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I K : PTm 1) (hI : le I D ∈ theory M x) (hs : TerminalJetExponential.scales a.p D I K ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x) (fits : tupleFits a.Q a.base a.records i ∈ theory M x)
    (E B G C m w : PTm 1) (F : PTm 2)
    (shape : setup (records a.records E B G C m a.Q b) a.records a.Q ∈ theory M x) :
    let T := records a.records E B G C m a.Q b
    let A := inputs (family T a.records a.Q)
    let r := width a.records a.Q
    let d := MinorSource.degree T a.records a.Q
    let U := volume a.Q b m
    let R := a.changedRow A r d U F
    let J := commonWidth A r d a.fullWords
    let u := a.shift D I d w
    let H := rowOrder a.p u (clearRow R a.words) i
    let P := H + guardDigits a.p (jetFunctional d U F) J
    nonzero (mass a T) ∈ theory M x →
    nonzero (entry R i) ∈ theory M x →
    (∀ l : PTm 1, lt l a.degree ∈ theory M x →
      let t := a.liftedSchur R (a.projectedLift P b l) (var 0)
      dvd (pw a.p (succ H)) (pw a.p u * zabs t) ∉ theory M x →
        pullbacks a T G C m b D I P J (size a) (nodes a)
          (coefficients a T P b l (pw a.p u)) F (theory M x)) →
    clearedEstimate a.p a.J D I K d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro T A r d U R J u H P nz hq test
  refine derivative_estimate a g hp D I K hI hs perm lim b hb ok i hi fits E B G C m w F shape hq ?_
  intro l hl t detected
  exact ⟨size a, nodes a, coefficients a T P b l (pw a.p u),
    grid_accuracy a T P b l (pw a.p u) hp hl nz, test l hl detected⟩

#print axioms grid_derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
