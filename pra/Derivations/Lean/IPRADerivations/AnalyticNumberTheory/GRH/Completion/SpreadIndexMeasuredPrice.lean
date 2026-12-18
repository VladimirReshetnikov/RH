import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateUnitProduct

/-! # Exact price of the measured packets

The true product uses the Gram determinant of the measured columns
and the signed volume attached to their local changes. A sufficient
bound uses just the product of the rounded source powers. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalPositiveCover (top bottom)
open RationalPrimeValuation (cap_mono)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateAccount (chart geometryAllowance)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def directChart :=
  let e := (w.directBasis S t D).frame
  let o := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  chart e.trace e.cut (w.selectedRank S t D) o e.power (w.scheduledSteps S t D)
    w.maps.width w.maps.width zero zero

def directGeometry :=
  geometryAllowance S t w.M D (w.selectedRank S t D) w.frame.trace.columns (w.directChart S t D)

def directVolume := (w.measuredUnits S t D).measuredVolume S t D

def directProduct :=
  let a := w.measuredUnits S t D
  let d := denominator S cutoffCoordinate t w.M
  let p := (w.directRadii S t D).enclosure (a.measuredGamma S t D) (w.directVolume S t D)
    d (w.directChart S t D).auxiliary
  (w.directGeometry S t D).productTest p d

def directVolumeTest (v : PTm 1) :=
  let q := w.measuredGram S t D
  let d := denominator S cutoffCoordinate t w.M
  (w.directGeometry S t D).unitTest d (w.directChart S t D).auxiliary (top q) (bottom q) v

theorem direct_product_iff
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏
      le (w.selectedRank S t D) w.frame.trace.columns) :
    (Γ ⊢[PRAAx] w.directProduct S t D) ↔
      (Γ ⊢[PRAAx] w.directVolumeTest S t D (w.directVolume S t D)) := by
  let a := w.measuredUnits S t D
  let d := denominator S cutoffCoordinate t w.M
  exact (w.directGeometry S t D).unit_test_iff d (w.directChart S t D).auxiliary
    (w.directRadii S t D) (a.measuredGamma S t D) (w.directVolume S t D) _ _
    (w.direct_radii S t D hr) (a.measured_prices S t D rfl rfl rfl rfl).andE₁

theorem direct_product_of_source
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏
      le (w.selectedRank S t D) w.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.directVolumeTest S t D (w.sourceVolume S t D)) :
    Γ ⊢[PRAAx] w.directProduct S t D := by
  apply (w.direct_product_iff S t D hr).mpr
  exact cap_mono ((w.measuredUnits S t D).measured_prices S t D rfl rfl rfl rfl).andE₂ h

#print axioms direct_product_iff
#print axioms direct_product_of_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
