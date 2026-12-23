import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalFrameReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerFrameAgreement

/-! # A single coefficient test per word of a cofinal filling

The label one forces positive degree. At that degree the comparison
with the lifted Fourier product implies both the denominator bound
and the top equality. The final rational identity is still exact. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute

open_ipra
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalNullFrame (tupleFits)
open TerminalNullFrame.LiftSubst.Theta (frameCurve frameAgreement frame_readback)
open TerminalNullFrame.MinorSource (records width)
open TerminalNullFrame.MinorSubst (degreeWord volume)
open TerminalNullFrame.SiteRead (tableBounds exactCounts fullLabels)
open TerminalNullFrame.SourceEvaluation (fillings)
open Totient (phi)

variable {M : PRAModel} {x : M.V}

theorem selected_degree_positive (s : Inputs) (u t B P p j W r V G Z : PTm 1) (route : LiftRoute)
    (cfg : activeData s u t B P p ∈ theory M x)
    (hj : lt j (data s u t B P).lifts ∈ theory M x) :
    let z := data s u t B P
    let a := route.selected z p j W
    route.applies z p ∈ theory M x →
    tableBounds V r (phi z.conductor) a.rank ∈ theory M x →
    exactCounts V a.counts (phi z.conductor) a.rank ∈ theory M x →
    le one (a.traceDegree r V a.rank G Z) ∈ theory M x := by
  intro z a mode columns hist
  have ok := selected_valid s u t B P p j W r V G Z route cfg hj mode columns hist
  ipra_derive [cfg,ok,columns,hist]
  have orig := cfg.andE₂.andE₂.andE₂.andE₂.andE₁
  have mult : _ ⊢[PRAAx] dvd (num 18480) a.D := dvd_mul_all _ orig
  have wide := le_trans (by ipra_le! : _ ⊢[PRAAx] le two (num 18480))
    (dvd_le_of_pos mult (Common.pos_of_one_le ok.andE₂.andE₂.andE₁))
  have far := (a.atTrace r V G Z).trace_degree_far r V G Z ok wide columns hist
  have near := ok.andE₂.andE₂.andE₂
  exact le_trans (le_trans near.andE₁ near.andE₂.andE₁) far

theorem factor_of_frame_agreement (gen : Generated M x) (s : Inputs) (u t B P p j y : PTm 1)
    (route : LiftRoute) (S r V G Z n W : PTm 1) (f F : PTm 2) (v k Cc Xc Cr l h w : PTm 1)
    (cfg : activeData s u t B P p ∈ theory M x)
    (hj : lt j (data s u t B P).lifts ∈ theory M x)
    (hv : neg (dvd p v) ∈ theory M x) (hk : neg (dvd p k) ∈ theory M x) :
    let z := data s u t B P
    let c := route.extensionDegree z p
    let a := route.selected z p j W
    let A := (a.atTrace r V G Z).network S r V a.rank
    let d := a.traceDegree r V a.rank G Z
    let D := a.branch.denominator p
    let L := volume A.Q a.rank r
    let T := records A.records (fullLabels r A.Q) V G Z r A.Q a.rank
    let R := A.changedRow (fillings T A.records A.Q) (width A.records A.Q) d L F
    route.applies z p ∈ theory M x →
    tableBounds V r (phi z.conductor) a.rank ∈ theory M x →
    exactCounts V a.counts (phi z.conductor) a.rank ∈ theory M x →
    lt n A.words ∈ theory M x → tupleFits A.Q A.base A.records n ∈ theory M x →
    (le one d ∈ theory M x →
      frameCurve a.branch A (theory M x) f d D (a.branch.rate p) c v Cc Xc l h w) →
    (∀ i : PTm 1, degreeWord d L i d ∈ theory M x →
      frameAgreement A a.rank d D c v z.conductor k Cr l h i (inst2 F i (var 0)) ∈ theory M x) →
    rationalEq y (route.correction z p j W V (entry R n)) ∈ theory M x →
    route.factor (theory M x) z p j y := by
  intro z c a A d D L T R mode columns hist hn fits curve entries eq
  have hd := selected_degree_positive s u t B P p j W r V G Z route cfg hj mode columns hist
  have guards := ipra_fact [cfg,mode] => extension_guards s u t B P p route cfg mode
  simp only [mem_and_iff,WordField.evenExtension] at guards
  obtain ⟨hp,_,_,_,_,⟨hc,_,_⟩,_⟩ := guards
  have hD := ipra_fact [hp] => (a.branch.scale_laws p hp).andE₂.andE₁
  have read (i : PTm 1) (hi : degreeWord d L i d ∈ theory M x) :=
    frame_readback (v := A) hp hd hD hc hv hi (entries i hi)
  exact factor_of_frame gen s u t B P p j y route S r V G Z n W f F v k Cc Xc Cr l h w
    cfg hj hv hk mode columns hist hn fits curve (fun i hi => (read i hi).1)
      (fun _ i hi => (read i hi).2) eq

#print axioms selected_degree_positive
#print axioms factor_of_frame_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
