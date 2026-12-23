import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSourceThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageAugmentedProduct

/-! # Valuation floors for an actual zero-mark source row

Use the empty sequence as the mark table. The same fitting tuple and
finite source give the floor with credit, and the full floor if the
early columns are covered at the original multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData

open_ipra
open LeanProofs.IPRA.Analysis.GradedExponential (collisionCredit)
open LeanProofs.IPRA.Analysis.RationalPrimeSumFloor (atLeast)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open LeanProofs.IPRA.Foundations.PermutationIncidence (constantOn constant_of_zero)
open TerminalNullFrame (slotCost tupleFits)
open TerminalNullFrame.LiftSubst.Theta (CurveBranch)
open TerminalNullFrame.LiftSubst (finiteSource)
open TerminalNullFrame.MinorSource (records width)
open TerminalNullFrame.MinorSubst (volume)
open TerminalNullFrame.SiteRead (tableBounds exactCounts fullLabels)
open TerminalNullFrame.SourceEvaluation (fillings)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier)

variable (z : SourceData) {M : PRAModel} {x : M.V}

theorem zero_mark_floors (gen : Generated M x) (p : PTm 1) (branch : CurveBranch)
    (h j g t S r V G Z i : PTm 1) (P : PTm 2)
    (active : (smallNonsplit z.twist p z.far ≐ one) ∈ theory M x)
    (bounds : z.stagePriceBounds h j g ∈ theory M x)
    (small : branch = .ramified →
      (le (p*z.lifts) z.near ⋏ le (p*z.lifts*succ z.rank) z.far) ∈ theory M x) :
    let a := z.primeStage p branch h j g zero t
    let A := a.network S r V a.rank
    let T := records A.records (fullLabels r A.Q) V G Z r A.Q a.rank
    let d := a.traceDegree r V a.rank G Z
    let R := A.changedRow (fillings T A.records A.Q) (width A.records A.Q) d (volume A.Q a.rank r) P
    let w := collisionCredit p (A.Q*(z.near*z.base))
    let k := z.primeThreshold p
    a.valid ∈ theory M x →
    tableBounds V r A.Q a.rank ∈ theory M x →
    exactCounts V a.counts A.Q a.rank ∈ theory M x →
    lt i A.words ∈ theory M x →
    tupleFits A.Q A.base A.records i ∈ theory M x →
    finiteSource A (theory M x) a.rank (branch.denominator p) d P →
    atLeast p (k - ZT.ofNat w) (entry R i) ∈ theory M x ∧
      (a.earlyCovered z.lifts (liftMultiplier z.lifts p) ∈ theory M x →
        atLeast p k (entry R i) ∈ theory M x) := by
  intro a A T d R w k ok columns rows hi fits compare
  let low := a.lower (slotCost p A.Q a.rank d) zero
  have paired : (zle (k - ZT.ofNat w) low ⋏
      (a.earlyCovered z.lifts (liftMultiplier z.lifts p) ⟶ zle k low)) ∈ theory M x := by
    cases branch with
    | inert =>
      ipra_derive [active,bounds,ok,columns,rows]
      exact z.stage_thresholds p .inert h j g zero t r V G Z active bounds
        (by intro impossible; cases impossible) ok columns rows
    | ramified =>
      ipra_derive [active,bounds,ok,columns,rows,cap := small rfl]
      exact z.stage_thresholds p .ramified h j g zero t r V G Z active bounds
        (fun _ => cap) ok columns rows
  have off : constantOn zero A.Q zero ∈ theory M x := by
    ipra_derive []
    exact constant_of_zero _ (.eqRefl _)
  have floor (e : ZT 1) (bound : zle e low ∈ theory M x) : atLeast p e (entry R i) ∈ theory M x :=
    a.unmarked_floor gen S r V G Z i P e ok off columns rows hi fits compare bound
  exact ⟨floor (k - ZT.ofNat w) paired.1, fun early => floor k (paired.2 early)⟩

#print axioms zero_mark_floors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData
