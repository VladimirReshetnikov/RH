import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformQuote
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateZeroCorrections

/-! # Uniform scalar corrections with computed margins

The scalar labels and filling charge are paid by construction. The
remaining matrix estimates and reference comparisons use the actual
margins, and the geometric inequality includes both signed prices. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGeneratorMargin (strict)
open TerminalLatticeSample (fieldInput compile side independentAt comparisonAt)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateAccount (rates chart geometryUsing initial geometry_of_zero)
open TerminalRateClearing (denominator)
open TerminalReferenceGram (filling_bound)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K : PTm 1)

def archGeometry (a : OrbitWitness) :=
  let b := a.maps
  let e := a.frame
  let r := a.selectedRank S t D
  let o := data S cutoffCoordinate t a.M (level S cutoffCoordinate t D)
  let C := chart e.trace e.cut r o e.power (a.scheduledSteps S t D) b.width b.width e.gamma e.volume
  geometryUsing S t a.M D r e.trace.columns C (initial e.arch)

theorem geometry_of_arch (a : OrbitWitness)
    (hm : Γ ⊢[PRAAx] le one a.frame.trace.degree) (hp : Γ ⊢[PRAAx] le one a.frame.power)
    (hg : a.frame.gamma = zero) (hv : a.frame.volume = zero)
    (price : Γ ⊢[PRAAx] archGeometry S t D a) :
    Γ ⊢[PRAAx] a.rateGeometry S t D := by
  let e := a.frame
  let o := data S cutoffCoordinate t a.M (level S cutoffCoordinate t D)
  let C := chart e.trace e.cut (a.selectedRank S t D) o e.power (a.scheduledSteps S t D)
    a.maps.width a.maps.width e.gamma e.volume
  have hz : Γ ⊢[PRAAx] le one C.clearing := Common.one_le_mul _ _ hm hp
  exact geometry_of_zero S t a.M D (a.selectedRank S t D) e.trace.columns C e.arch hz
    (congrArg ZB.ofNat hg) (congrArg ZB.ofNat hv) price

def uniformCaps :=
  let v := w.uniformQuote S t D K
  let o := v.orbit
  let a := (v.uniformRatios S t D).selected S t D
  let e := a.frame
  let k := a.selectedRank S t D
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  let b := e.margin
  let c := compile e.trace e.cut k e.u
  fieldInput o.profile o.frame.cut (o.selectedRank S t D) ⋏ o.addressTests S t D ⋏
    (strict b.selected rate.selectedCap ⋏ strict b.short rate.shortCap ⋏
      side k b c c.conjugate ⋏ side k b c c.original) ⋏
    lt e.i e.trace.degree ⋏ independentAt e.trace e.cut k e.u e.i ⋏
    comparisonAt e.trace e.cut k b.filling e.J e.V e.u e.i ⋏ archGeometry S t D a

theorem uniform_filling :
    let v := w.uniformQuote S t D K
    let e := ((v.uniformRatios S t D).selected S t D).frame
    Γ ⊢[PRAAx] TerminalGeneratorFilling.filling e.trace.filling e.trace.rows e.trace.coordinates
      e.margin.filling := by
  intro v e
  simp only [v,e,uniformQuote,uniformRatios,selected,prepared,OrbitWitness.withBasis,OrbitWitness.profile,
    TerminalTraceGram.Data.withBasis,orbit,computedRatios,withRatios,OrbitWitness.withRatios,
    TerminalLatticeSample.ratioData,TerminalLatticeSample.signedRadii]
  exact filling_bound _ _ _

theorem uniform_of_caps (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M))
    (hp : Γ ⊢[PRAAx] le one w.frame.power)
    (h : Γ ⊢[PRAAx] w.uniformCaps S t D K) :
    Γ ⊢[PRAAx] (w.uniformQuote S t D K).uniformTests S t D := by
  dsimp only [uniformCaps] at h
  ipra_rcases h as ⟨field,addr,caps,hi,ind,comp,price⟩
  have fill := w.uniform_filling (Γ := Γ) S t D K
  have est := w.uniform_estimates S t D K field.andE₁ hd (.andI fill caps)
  refine .andI field (.andI addr (.andI est (.andI hi (.andI ind (.andI comp ?_)))))
  let v := w.uniformQuote S t D K
  let a := (v.uniformRatios S t D).selected S t D
  refine geometry_of_arch S t D a ?_ ?_ ?_ ?_ price
  all_goals
    simp only [a,v,uniformQuote,uniformRatios,selected,prepared,OrbitWitness.withBasis,
      OrbitWitness.profile,TerminalTraceGram.Data.withBasis,orbit,computedRatios,withRatios,
      OrbitWitness.withRatios,TerminalLatticeSample.ratioData]
  · exact field.andE₁
  · exact hp

#print axioms geometry_of_arch
#print axioms uniform_filling
#print axioms uniform_of_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
