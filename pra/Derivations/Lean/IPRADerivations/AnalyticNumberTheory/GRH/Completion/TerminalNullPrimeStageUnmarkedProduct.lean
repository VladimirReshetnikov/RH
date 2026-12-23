import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageUnmarked
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageProduct

/-! # The unmarked comparison has no recorded charge

The finite coefficient identities are still required. The resulting valuation
estimate applies to every multiplier, including the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open LeanProofs.IPRA.Foundations.PermutationIncidence (constantOn)
open MinorSource (records width)
open MinorSubst (volume)
open SourceEvaluation (fillings)
open SiteRead (tableBounds exactCounts fullLabels)
open RationalPrimeSumFloor (atLeast)
open RationalArithmetic (multiply)
open Totient (phi)

variable {M : PRAModel} {x : M.V} (a : PrimeStage 1)

theorem unmarked_comparison (gen : Generated M x) (S t V b G Z i c : PTm 1) (L : PTm 2)
    (ok : a.valid ∈ theory M x) (hb : le b a.rank ∈ theory M x)
    (off : constantOn a.marks (phi a.D) zero ∈ theory M x)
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
    LiftSubst.finiteSource A (theory M x) b (a.branch.denominator a.p) d L →
    atLeast a.p (RationalPrimeValuation.value a.p c + a.lower cost zero)
      (multiply c (entry R i)) ∈ theory M x := by
  intro A T d r R cost hi fits compare
  refine a.comparison_product gen S t V b G Z i zero c L ok hb columns rows hi fits ?_ compare
  ipra_derive [ok,off,columns]
  exact le_congr (a.unmarked_charge S t V b ok off columns).eqSymm (.eqRefl _) (le_refl _)

#print axioms unmarked_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
