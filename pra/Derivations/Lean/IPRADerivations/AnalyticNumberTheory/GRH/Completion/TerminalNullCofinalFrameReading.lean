import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalExtension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalSelectedStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageFrame

/-! # Reading a factor from the Fourier coefficients of its filling

Choose the extension from the prime and route before reading a single
lift. The tuple and coefficient tests use the stage after marking and
the last digit of the trace. Only the final rational identity carries
the correction for a short orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalNullFrame (tupleFits)
open TerminalNullFrame.LiftSubst.Theta (frameCurve frameTop)
open TerminalNullFrame.MinorSource (records width)
open TerminalNullFrame.MinorSubst (degreeWord volume)
open TerminalNullFrame.SiteRead (tableBounds exactCounts fullLabels)
open TerminalNullFrame.SourceEvaluation (fillings)
open Totient (phi)

variable {M : PRAModel} {x : M.V}

theorem factor_of_frame (gen : Generated M x) (s : Inputs) (u t B P p j y : PTm 1) (route : LiftRoute)
    (S r V G Z n W : PTm 1) (f F : PTm 2) (v k Cc Xc Cr l h w : PTm 1)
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
      integral p (multiply (natCode (pw p (d+quo d D))) (inst2 F i (var 0))) ∈ theory M x) →
    (le one d ∈ theory M x → ∀ i : PTm 1, degreeWord d L i d ∈ theory M x →
      frameTop A a.rank d D c v z.conductor k Cr l h i (inst2 F i (var 0)) ∈ theory M x) →
    rationalEq y (route.correction z p j W V (entry R n)) ∈ theory M x →
    route.factor (theory M x) z p j y := by
  intro z c a A d D L T R mode columns hist hn fits curve ints top eq
  have ok := selected_valid s u t B P p j W r V G Z route cfg hj mode columns hist
  have guards := ipra_fact [cfg,mode] => extension_guards s u t B P p route cfg mode
  simp only [mem_and_iff,WordField.evenExtension] at guards
  obtain ⟨hp,_,odd,_,_,⟨hc,hdiv,_⟩,_⟩ := guards
  have theta := a.comparison_at_trace gen f F S r V G Z c v k Cc Xc Cr l h w
    ok odd hc hv hdiv hk curve ints top
  have hD := ipra_fact [hp] => (a.branch.scale_laws p hp).andE₂.andE₁
  have src := TerminalNullFrame.LiftSubst.finite_of_local A gen a.rank _ d F hp hD
    (TerminalNullFrame.LiftSubst.Theta.local_of_comparison A gen a.rank _ d F hp theta)
  exact factor_of_selected _ z p j y S r V G Z n W F route columns hist ⟨hn,fits,src,eq⟩

#print axioms factor_of_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
