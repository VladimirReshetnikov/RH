import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFiniteSelector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSelector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetPrice
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeSumFloor

/-! # Product floors from a theta comparison or a finite source

These two paths in section 9 of the frontier report use exactly the
trace height of the changed row. In both cases the tariff for the
entry is adjusted by the valuation of the multiplying coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 2650000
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
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open RationalPrimeSumFloor (atLeast)
open ReplayLinear (gridWidth tariffsAt)
open SiteRead (tableBounds fullNetwork fullLabels)
open GradeBudget (enough histogram)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem comparison_product_floor (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (i V G Z w : PTm 1) (L : PTm 2) (c : PTm 1) (k : ZT 1)
    (columns : tableBounds V a.m a.Q b ∈ theory M x) :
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
    LiftSubst.Theta.comparison a (theory M x) b D d L →
    (nonzero c ∈ theory M x → nonzero (entry R i) ∈ theory M x →
      selectorTariff A.p A.J D I C d (slotCost A.p A.Q b d) w A.fees
        (k - RationalPrimeValuation.value A.p c) ∈ theory M x) →
    atLeast A.p k (RationalArithmetic.multiply c (entry R i)) ∈ theory M x := by
  intro A W E T Y r d U R hi fits num charge compare tariff
  exact M.sound (Γ := []) (GradedExponential.priced_product_floor A.p A.J D I C d
    (slotCost A.p A.Q b d) w A.fees c (entry R i) k) ![x] (by simp) hp hs
    (fun hn => theta_selector a g hp D I C hI hs perm lim b hb i V G Z w L columns
      hi fits num charge hn compare) tariff

theorem finite_product_floor (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (i V G Z w : PTm 1) (L : PTm 2) (c : PTm 1) (k : ZT 1)
    (columns : tableBounds V a.m a.Q b ∈ theory M x) :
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
    LiftSubst.finiteSource a (theory M x) b D d L →
    (nonzero c ∈ theory M x → nonzero (entry R i) ∈ theory M x →
      selectorTariff A.p A.J D I C d (slotCost A.p A.Q b d) w A.fees
        (k - RationalPrimeValuation.value A.p c) ∈ theory M x) →
    atLeast A.p k (RationalArithmetic.multiply c (entry R i)) ∈ theory M x := by
  intro A W E T Y r d U R hi fits num charge src tariff
  exact M.sound (Γ := []) (GradedExponential.priced_product_floor A.p A.J D I C d
    (slotCost A.p A.Q b d) w A.fees c (entry R i) k) ![x] (by simp) hp hs
    (fun hn => finite_selector a g hp D I C hI hs perm lim b hb i V G Z w L columns
      hi fits num charge hn src) tariff

#print axioms comparison_product_floor
#print axioms finite_product_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
