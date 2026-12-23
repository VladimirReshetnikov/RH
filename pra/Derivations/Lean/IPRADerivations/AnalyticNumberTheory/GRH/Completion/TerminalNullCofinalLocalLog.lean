import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalFrameAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLocalLog

/-! # Reading a cofinal factor with the logarithm in the base ring

Use the prime tests to supply the quadratic and extension guards. The
two branches give the unit and the complete slope table. The remaining
word comparison takes place at the image of the base curve. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalNullFrame (tupleFits)
open TerminalNullFrame.LiftSubst.Theta
open TerminalNullFrame.MinorSource (records width)
open TerminalNullFrame.MinorSubst (degreeWord volume)
open TerminalNullFrame.SiteRead (tableBounds exactCounts fullLabels)
open TerminalNullFrame.SourceEvaluation (fillings)
open Totient (phi)

variable {M : PRAModel} {x : M.V}

theorem factor_of_local_log (gen : Generated M x) (s : Inputs) (u t B P p j y : PTm 1)
    (route : LiftRoute) (S r V G Z n W : PTm 1) (F : PTm 2) (v k Cr l h U C w : PTm 1)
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
    let R := A.changedRow (fillings T A.records A.Q) (width A.records A.Q) d L F
    route.applies z p ∈ theory M x →
    tableBounds V r (phi z.conductor) a.rank ∈ theory M x →
    exactCounts V a.counts (phi z.conductor) a.rank ∈ theory M x →
    lt n A.words ∈ theory M x → tupleFits A.Q A.base A.records n ∈ theory M x →
    localLog a.branch (theory M x) p d z.twist v l h U C w →
    (∀ i : PTm 1, degreeWord d L i d ∈ theory M x →
      frameAgreement A a.rank d D c v z.conductor k Cr (inst2 packedEvalBody l e)
        (inst2 packedEvalBody h e) i (inst2 F i (var 0)) ∈ theory M x) →
    rationalEq y (route.correction z p j W V (entry R n)) ∈ theory M x →
    route.factor (theory M x) z p j y := by
  intro z c a A d D e L T R mode columns hist hn fits test entries eq
  have hd := selected_degree_positive s u t B P p j W r V G Z route cfg hj mode columns hist
  have guards := ipra_fact [cfg,mode] => extension_guards s u t B P p route cfg mode
  simp only [mem_and_iff,WordField.evenExtension] at guards
  obtain ⟨hp,odd,_,_,_,⟨hc,_,even⟩,roots⟩ := guards
  have miss : a.branch = .inert → noRoot p z.twist ∈ theory M x := by
    intro inert
    cases route with
    | ramified => cases inert
    | marked => exact (mem_and_iff.mp roots).1
    | ordinary | auxiliary => exact roots
  obtain ⟨hv,curve⟩ := log_frame_of_local a.branch A gen d c z.twist v l h U C w
    hp hd hc odd even miss test
  exact factor_of_frame_agreement gen s u t B P p j y route S r V G Z n W
    (composeBody slopeProgram packedEvalBody) F v k _ _ Cr _ _ _
    cfg hj hv hk mode columns hist hn fits (fun _ => curve) entries eq

#print axioms factor_of_local_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
