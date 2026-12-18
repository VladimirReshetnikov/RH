import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformQuote

/-! # Trace and local data on the measured basis

The two packets share the stored matrix W. The scalar prices used in
the archimedean estimates are exactly the labels compiled from this
list. Both finite correction rows vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalAddressMap (decoderList)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixAlgebra (identityMat)
open RationalPolynomialDiagonal (amount_nonzero)
open RationalPrimeValuation (absCross nonzero prescribed_nonzero)
open TerminalIndexStack.BasisExponents (uniformTop gammaTop unitBottom gammaScale gamma_nonzero
  gamma_live uniform_live gamma_binary readerAmount unit_amount)
open TerminalLatticeSample (unitList binary_unitDecoder ratioData ratioList compile constantLabels
  basis_labels signedRadii signedQuote estimates_of_signed matrixEstimates estimates
  gammaIndex volumeIndex grid advanceGrid fieldInput liveEntries live_of_nonzero)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)
open TerminalReferenceGram (budget)
open private RegularWitness.live_on_basis from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularRatios

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D K : PTm 1)

def measuredGamma := gammaScale w.measuredProfile w.frame.cut (w.selectedRank S t D)

def measuredList :=
  let a := w.measuredProfile
  let L := w.frame.cut
  let r := w.selectedRank S t D
  let V := uniformTop a L r (w.basisAllowance S t D) (ZT.ofNat zero) (w.measuredHorizon S t D)
  ratioList a L (gammaTop a L r) (unitBottom a) V (unitBottom a)

def measuredBasis : OrbitWitness :=
  let a := w.measuredProfile
  let T := w.measuredList S t D
  let r := w.selectedRank S t D
  { w with frame := { w.frame with
    trace := (ratioData a w.frame.cut).withBasis r (length T)
    cut := a.basisCut T r (w.selectedW S t D)
    gamma := zero, volume := zero, change := w.measuredMixed S t D } }

def measuredAssembly : OrbitWitness :=
  let a := w.measuredBasis S t D
  let e := a.frame
  let f := w.measuredProfile
  let g := w.measuredGamma S t D
  let v := w.measuredVolume S t D
  let d := denominator S cutoffCoordinate t w.M
  let A := signedQuote e.arch g v d K
  let b := signedRadii { e.margin with filling := budget f.filling f.rows f.coordinates } g v
  let rate := rates A d e.trace.columns
  { a with frame := { e with
    arch := A, margin := b
    j := gammaIndex e.trace e.cut, l := volumeIndex e.trace e.cut
    u := e.u + grid e.trace e.cut (w.selectedRank S t D) rate b +
      advanceGrid e.trace e.cut b.filling e.J e.V } }

theorem measured_readings_eq :
    (w.measuredAssembly S t D K).localReadings S t D = w.measuredReadings S t D := rfl

theorem measured_labels :
    let a := w.measuredAssembly S t D K
    let e := a.frame
    let d := compile e.trace e.cut (a.selectedRank S t D) e.u
    Γ ⊢[PRAAx] constantLabels d.gamma e.trace.degree (w.measuredGamma S t D) ⋏
      constantLabels d.volume e.trace.degree (w.measuredVolume S t D) := by
  intro a e d
  exact basis_labels w.measuredProfile w.frame.cut (w.measuredGamma S t D) (w.measuredVolume S t D)
    (w.selectedRank S t D) (w.selectedW S t D) (a.selectedRank S t D) e.u

theorem measured_estimates (hm : Γ ⊢[PRAAx] le one w.measuredProfile.degree)
    (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M)) :
    let a := w.measuredAssembly S t D K
    let e := a.frame
    let k := a.selectedRank S t D
    let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
    (Γ ⊢[PRAAx] matrixEstimates e.trace e.cut k rate e.margin e.u) →
      (Γ ⊢[PRAAx] estimates e.trace e.cut k rate e.margin e.u) := by
  intro a e k rate mat
  let f := w.measuredProfile
  let b := { w.frame.margin with filling := budget f.filling f.rows f.coordinates }
  have hg : Γ ⊢[PRAAx] nonzero (w.measuredGamma S t D) :=
    gamma_nonzero f w.frame.cut (w.selectedRank S t D)
  have hv : Γ ⊢[PRAAx] nonzero (w.measuredVolume S t D) :=
    amount_nonzero _ (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _)
  exact estimates_of_signed e.trace e.cut k w.frame.arch b e.u _ _ _ K hm
    (w.measured_labels S t D K) hg hv hd mat

theorem measured_live
    (field : Γ ⊢[PRAAx] fieldInput w.measuredProfile w.frame.cut (w.selectedRank S t D)) :
    let a := w.measuredAssembly S t D K
    let e := a.frame
    let k := a.selectedRank S t D
    Γ ⊢[PRAAx] fieldInput e.trace e.cut k ⋏ liveEntries e.trace e.cut k e.j e.l := by
  intro a e k
  let f := w.measuredProfile
  let L := w.frame.cut
  let r := w.selectedRank S t D
  let z := w.basisAllowance S t D
  let N := w.measuredHorizon S t D
  have hm : Γ ⊢[PRAAx] le one f.degree := field.andE₁
  have h := RegularWitness.live_on_basis (gammaTop f L r) (unitBottom f)
    (uniformTop f L r z (ZT.ofNat zero) N) (unitBottom f) f L r (w.selectedW S t D)
    field (.orI₂ (gamma_live f L r hm)) (uniform_live f L r z (ZT.ofNat zero) N hm)
  exact .andI h.andE₁ (live_of_nonzero e.trace e.cut k h.andE₂.andE₁ h.andE₂.andE₂)

def sourceVolume :=
  readerAmount (w.basisAllowance S t D) (ZT.ofNat zero) (w.measuredHorizon S t D)
    (w.selectedRank S t D)

theorem measured_prices (cut : w.frame.cut = decoderList unitList)
    (deg : w.measuredProfile.degree = one)
    (id : w.measuredProfile.filling = identityMat w.measuredProfile.coordinates)
    (sq : w.measuredProfile.rows = w.measuredProfile.coordinates) :
    let u := w.measuredVolume S t D
    let v := w.sourceVolume S t D
    Γ ⊢[PRAAx] w.measuredGamma S t D ≐ scalarOne ⋏ le (absCross u v) (absCross v u) := by
  dsimp only [measuredGamma,measuredVolume]
  rw [cut]
  exact .andI (gamma_binary _ _ _ (by rw [deg]; exact binary_unitDecoder) id sq)
    (unit_amount _ _ _ _ _ deg id sq)

#print axioms measured_readings_eq
#print axioms measured_labels
#print axioms measured_estimates
#print axioms measured_live
#print axioms measured_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
