import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageAugmented
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageUnmarkedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeProductFloor

/-! # The unscaled entry of an unmarked changed row

Use the common threshold directly when all collisions are covered.
For the prime-power column use the threshold less the per-lift credit
from `augmented_threshold`. Both cases use the same theta comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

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
open RationalPrimeValuationOrder (atLeast_mono atLeast_cancel_factor)
open RationalGaussianEmbedding (scalarOne)
open Totient (phi)

variable {M : PRAModel} {x : M.V}

theorem unmarked_floor (a : PrimeStage 1) (gen : Generated M x)
    (S t V G Z i : PTm 1) (P : PTm 2) (k : ZT 1)
    (ok : a.valid ∈ theory M x)
    (off : constantOn a.marks (phi a.D) zero ∈ theory M x)
    (columns : tableBounds V t (phi a.D) a.rank ∈ theory M x)
    (rows : exactCounts V a.counts (phi a.D) a.rank ∈ theory M x) :
    let A := a.network S t V a.rank
    let T := records A.records (fullLabels t A.Q) V G Z t A.Q a.rank
    let d := a.traceDegree t V a.rank G Z
    let r := width A.records A.Q
    let R := A.changedRow (fillings T A.records A.Q) r d (volume A.Q a.rank t) P
    let cost := slotCost a.p A.Q a.rank d
    lt i A.words ∈ theory M x →
    tupleFits A.Q A.base A.records i ∈ theory M x →
    LiftSubst.Theta.comparison A (theory M x) a.rank (a.branch.denominator a.p) d P →
    zle k (a.lower cost zero) ∈ theory M x →
    atLeast a.p k (entry R i) ∈ theory M x := by
  intro A T d r R cost hi fits compare low
  have widthBound : le a.rank a.rank ∈ theory M x := by
    ipra_derive []
    exact le_refl _
  have bound := a.unmarked_comparison gen S t V a.rank G Z i scalarOne P
    ok widthBound off columns rows hi fits compare
  ipra_derive [ok,low,bound]
  exact atLeast_mono low (atLeast_cancel_factor ok.andE₁ RationalPrimeValuation.nonzero_one bound)

#print axioms unmarked_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
