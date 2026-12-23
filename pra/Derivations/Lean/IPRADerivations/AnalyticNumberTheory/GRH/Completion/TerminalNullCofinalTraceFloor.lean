import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalLiftProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalTraceSamples

/-! # A valuation bound from one comparison after changing the row

Generate the row using ordinary rational samples of the finite trace.
Apply the correction for a short orbit before comparing. The claimed
entry need only agree at the signed precision of the desired bound. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (packedEvalBody)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_refl)
open RationalPrimeDivisibility (agreesAt)
open RationalSignedInteger (natCode)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalNullFrame (tupleFits)
open TerminalNullFrame.LiftSubst.Theta
open TerminalNullFrame.MinorSource (records width)
open TerminalNullFrame.MinorSubst (volume)
open TerminalNullFrame.SiteRead (tableBounds exactCounts fullLabels)
open TerminalNullFrame.SourceEvaluation (fillings)
open Totient (phi)

variable {M : PRAModel} {x : M.V}

theorem sampled_of_trace_samples (gen : Generated M x) (s : Inputs) (u t B P p j y : PTm 1)
    (route : LiftRoute) (S r V G Z n W v k Cr l h U C w weight : PTm 1)
    (cfg : activeData s u t B P p ∈ theory M x)
    (hj : lt j (data s u t B P).lifts ∈ theory M x) (hk : neg (dvd p k) ∈ theory M x) :
    let z := data s u t B P
    let c := route.extensionDegree z p
    let a := route.selected z p j W
    let A := (a.atTrace r V G Z).network S r V a.rank
    let d := a.traceDegree r V a.rank G Z
    let D := a.branch.denominator p
    let e := frameParameterData A d D c v
    let L := volume A.Q a.rank r
    let T := records A.records (fullLabels r A.Q) V G Z r A.Q a.rank
    let F := frameSamples A a.rank d D c v z.conductor k Cr
      (inst2 packedEvalBody l e) (inst2 packedEvalBody h e) weight
    let R := A.changedRow (fillings T A.records A.Q) (width A.records A.Q) d L F
    let y' := route.correction z p j W V (entry R n)
    let K := route.target z p
    let m := natCode (pw p K.neg)
    route.applies z p ∈ theory M x →
    tableBounds V r (phi z.conductor) a.rank ∈ theory M x →
    exactCounts V a.counts (phi z.conductor) a.rank ∈ theory M x →
    lt n A.words ∈ theory M x → tupleFits A.Q A.base A.records n ∈ theory M x →
    localLog a.branch (theory M x) p d z.twist v l h U C w →
    agreesAt p K.pos (multiply m y) (multiply m y') ∈ theory M x →
    route.sampledFactor (theory M x) z p j y := by
  intro z c a A d D e L T F R y' K m mode columns hist hn fits test eq
  have hd := selected_degree_positive s u t B P p j W r V G Z route cfg hj mode columns hist
  have guards := ipra_fact [cfg,mode] => extension_guards s u t B P p route cfg mode
  simp only [mem_and_iff,WordField.evenExtension] at guards
  obtain ⟨hp,odd,_,_,_,⟨hc,_,_⟩,_⟩ := guards
  have samples := projected_samples a.branch A a.rank d c v z.conductor k Cr
    (inst2 packedEvalBody l e) (inst2 packedEvalBody h e) weight hp odd hd
    (ipra_fact [hc] => le_trans Common.one_le_two hc)
  have row := factor_of_local_log gen s u t B P p j y' route S r V G Z n W F v k Cr l h U C w
    cfg hj hk mode columns hist hn fits test (.inr samples) (by
      ipra_derive []
      exact rationalEq_refl y')
  exact ⟨y',row,eq⟩

#print axioms sampled_of_trace_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
