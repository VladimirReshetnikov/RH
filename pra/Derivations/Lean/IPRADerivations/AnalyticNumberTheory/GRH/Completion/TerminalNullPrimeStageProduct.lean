import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProductFloor
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder

/-! # From a theta comparison to the factorial prime bound

The caller supplies the theta comparison for the same network
and the charge for the recorded filling. The branch and the exact
selector counts determine the remaining exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff)
open MinorSource (records width)
open MinorSubst (volume)
open SourceEvaluation (fillings)
open SiteRead (tableBounds exactCounts fullLabels)
open ReplayLinear (tariffsAt)
open GradedExponential (selectorCeiling)
open RationalPrimeSumFloor (atLeast)
open RationalArithmetic (multiply)
open Totient (phi)

variable {M : PRAModel} {x : M.V} (a : PrimeStage 1)

theorem comparison_product (gen : Generated M x) (S t V b G Z i w c : PTm 1) (L : PTm 2)
    (ok : a.valid ∈ theory M x) (hb : le b a.rank ∈ theory M x)
    (columns : tableBounds V t (phi a.D) b ∈ theory M x)
    (rows : exactCounts V a.counts (phi a.D) a.rank ∈ theory M x) :
    let A := a.network S t V b
    let T := records A.records (fullLabels t A.Q) V G Z t A.Q b
    let d := a.traceDegree t V b G Z
    let r := width A.records A.Q
    let R := A.changedRow (fillings T A.records A.Q) r d (volume A.Q b t) L
    let cost := slotCost a.p A.Q b d
    lt i A.words ∈ theory M x →
    tupleFits A.Q A.base A.records i ∈ theory M x →
    le (MinorBudget.total MinorBudget.chargeBody A.records (tariffsAt A b) V A.Q) w ∈ theory M x →
    LiftSubst.Theta.comparison A (theory M x) b (a.branch.denominator a.p) d L →
    atLeast a.p (RationalPrimeValuation.value a.p c + a.lower cost w) (multiply c (entry R i)) ∈ theory M x := by
  intro A T d r R cost hi fits charge compare
  have data : a.priced S t V b G Z w ∈ theory M x := by
    ipra_derive [ok,hb,columns,rows]
    exact a.price_at_records S t V b G Z w ok hb columns rows
  simp only [priced, mem_and_iff] at data
  obtain ⟨hp,perm,lim,hI,hs,num,lower⟩ := data
  let D := a.branch.denominator a.p
  let I := a.branch.rate a.p
  let C := a.branch.scale a.p
  have bound : atLeast a.p (RationalPrimeValuation.value a.p c + selectorCeiling a.p A.J D I C d cost w A.fees)
      (multiply c (entry R i)) ∈ theory M x :=
    M.sound (Γ := []) (GradedExponential.priced_product_ceiling a.p A.J D I C d cost w A.fees c
      (entry R i)) ![x] (by simp) hp hs
      (fun nz => LiftDual.theta_selector A gen hp D I C hI hs perm lim b hb i V G Z w L
        columns hi fits num charge nz compare)
  ipra_derive [lower,bound]
  exact RationalPrimeValuationOrder.atLeast_mono (IntOrder.zle_add (IntOrder.zle_refl _) lower) bound

#print axioms comparison_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
