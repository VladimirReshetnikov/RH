import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCeiling
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalCoveredRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredRate

/-! Price the column peak at integer scale before choosing any
determinant. The harmonic mesh covers the summed prime error. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open RationalIndependentColumns (columnCap peak_cap)
open RationalLogarithmRate (under rounded under_rounded change_scale)
open RationalPositiveCover (top bottom)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateAccount (demand classTest prime_test_of_class)
open TerminalRateClearing (denominator)
open TerminalRateSelected (limit)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def classPrice (b : ZT 1) :=
  let o := w.orbit
  classTest S t w.M D (o.selectedRank S t D) o.frame.trace.columns (o.directChart S t D) b

def peakPrice (j : PTm 1) :=
  let q := w.poolPeak S t D
  w.classPrice S t D (rounded (top q) (bottom q) j one)

variable (left : S.leftModulus = num 18480)
  (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
  (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
  (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
  (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
  (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D)

include left sources large div bounds orbit

theorem measured_of_class {q A C : PTm 1} {b : ZT 1}
    (cap : Γ ⊢[PRAAx] columnCap w.orbit.maps.G (w.orbit.inputPool S t D)
      w.orbit.maps.target w.orbit.maps.width q)
    (bound : Γ ⊢[PRAAx] bounded (embed q) A C)
    (rate : Γ ⊢[PRAAx] under A C one b)
    (pay : Γ ⊢[PRAAx] w.classPrice S t D b) :
    Γ ⊢[PRAAx] w.orbit.directVolumeTest S t D (w.orbit.sourceVolume S t D) := by
  let x := cutoffCoordinate
  let o := data S x t w.M (level S x t D)
  let r := w.orbit.selectedRank S t D
  let z := w.orbit.directChart S t D
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have clock := TerminalGainArchSharedClock.paid S x t D
    (succ (demand z o r (denominator S x t w.M))) (z.extent o) sources.andE₁ sources.andE₂ places
  have hm := le_trans (Common.one_le_succ _) clock.andE₂.andE₂.andE₁
  have hs : Γ ⊢[PRAAx] le one (w.measuredScale S t D) :=
    Common.one_le_mul _ _ (GammaEulerMesh.factorial_positive _)
      (Common.one_le_mul _ _ hm (GammaEulerMesh.factorial_positive _))
  have hr := w.orbit.rank_bounds S t D left sources large div bounds orbit
  have fit := prime_test_of_class S t w.M D r w.orbit.frame.trace.columns z b left sources
    large div orbit.andE₁.andE₁ bounds hr.andE₁ (le_refl one) orbit.andE₁.andE₂.andE₁ pay
  apply w.direct_of_bound S t D orbit cap rate.andE₁.andE₂ bound
  apply w.measured_source_power S t D left sources large div bounds orbit _ fit
  apply change_scale (le_refl one) hs rate
  apply ZT.derive
  simp only [measuredScale,r,z,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one]
  ring

theorem measured_of_peak_price (j : PTm 1)
    (pay : Γ ⊢[PRAAx] w.peakPrice S t D j) :
    Γ ⊢[PRAAx] w.orbit.directVolumeTest S t D (w.orbit.sourceVolume S t D) := by
  let q := w.poolPeak S t D
  have pos := RationalPositiveCover.positive (Γ := Γ) q
  exact w.measured_of_class S t D left sources large div bounds orbit (peak_cap _ _ _ _)
    (RationalPositiveCover.radius q) (under_rounded j pos.andE₁ pos.andE₂ (le_refl one)) pay

#print axioms measured_of_class
#print axioms measured_of_peak_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
