import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFiniteSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPlanSelector

/-! The simultaneous natural congruences suffice for the cleared estimate at every eligible row. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open MinorSource (records sites targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open SourceEvaluation (fillings)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open ReplayLinear (gridWidth tariffsAt)
open SiteRead (tableBounds fullNetwork fullLabels)
open GradeBudget (enough histogram)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem finite_selector (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (i V G Z w : PTm 1) (L : PTm 2) (columns : tableBounds V a.m a.Q b ∈ theory M x) :
    let A := fullNetwork a V b
    let W := tariffsAt A b
    let E := fullLabels A.m A.Q
    let T := records A.records E V G Z A.m A.Q b
    let Y := targets T A.records A.Q
    let r := width A.records A.Q
    let d := traceHeightSum Y r r
    let U := volume A.Q b A.m
    let R := A.changedRow (fillings T A.records A.Q) r d U L
    lt i A.words ∈ theory M x →
    tupleFits A.Q A.base A.records i ∈ theory M x →
    enough (histogram A V) A.counts A.Q A.N ∈ theory M x →
    le (MinorBudget.total MinorBudget.chargeBody A.records W V A.Q) w ∈ theory M x →
    nonzero (entry R i) ∈ theory M x →
    LiftSubst.finiteSource a (theory M x) b D d L →
    clearedEstimate A.p A.J D I C d (slotCost A.p A.Q b d) w A.fees (entry R i) ∈ theory M x := by
  intro A W E T Y r d U R hi fits num charge hq it
  exact plan_selector a g hp D I C hI hs perm lim b hb i V G Z w L columns hi fits num charge hq
    (LiftSubst.planned_of_finite a b D d L g hp hs.1 it)

#print axioms finite_selector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
