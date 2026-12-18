import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRatePrimeTest

/-! Apply the prime balance at the measured chart. The scheduled
horizon covers every prime in the source volume. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (placePeriod)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateAccount (primeScale schedule demand available_eq_residual unit_of_prime_test)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateSelected (limit)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def measuredScale :=
  let o := w.orbit
  primeScale S t w.M D (o.selectedRank S t D) (o.directChart S t D)

def measuredBalance (b : ZT 1) :=
  let o := w.orbit
  TerminalRateAccount.primeTest S t w.M D (o.selectedRank S t D) o.frame.trace.columns (o.directChart S t D) b

variable (left : S.leftModulus = num 18480)
  (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
  (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
  (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
  (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
  (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D)

include left sources large div bounds orbit

theorem measured_source_power {A C : PTm 1} {b : ZT 1}
    (rate : Γ ⊢[PRAAx] under A C (w.measuredScale S t D) b)
    (pay : Γ ⊢[PRAAx] w.measuredBalance S t D b) :
    Γ ⊢[PRAAx] w.orbit.measuredPowerTest S t D A C (w.orbit.sourceVolume S t D) := by
  let x := cutoffCoordinate
  let p := level S x t D
  let o := data S x t w.M p
  let r := w.orbit.selectedRank S t D
  let v := w.orbit.frame.trace.columns
  let z := w.orbit.directChart S t D
  let a := schedule S x t w.M p D r z
  let K := denominator S x t w.M
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hB := orbit.andE₁.andE₁
  have hd := (exact_scale S x t w.M sources.andE₁ sources.andE₂ places hB).andE₁
  have hf : Γ ⊢[PRAAx] le one (fullCount S.leftModulus x) := by
    refine CenteredGeometricPrimeModelGuard.totient_positive (conductor _ _) ?_
    unfold conductor
    exact Common.one_le_mul _ _ sources.andE₁.andE₁ (by ipra_pos using [placePeriod])
  have hr := w.orbit.rank_bounds S t D left sources large div bounds orbit
  have net := available_eq_residual S t w.M D r v z left sources large div hB bounds hr.andE₂
  have orig : Γ ⊢[PRAAx] dvd (num 18480) S.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have win := (TerminalRateSelected.selected S x t w.M D sources.andE₁ sources.andE₂ large orig div
    bounds.andE₁ bounds.andE₂).andE₂.andE₂.andE₂
  have clock := TerminalGainArchSharedClock.paid S x t D (succ (demand z o r K))
    (z.extent o) sources.andE₁ sources.andE₂ places
  have hm : Γ ⊢[PRAAx] le one a.mesh :=
    le_trans (Common.one_le_succ _) clock.andE₂.andE₂.andE₁
  have hl : Γ ⊢[PRAAx] le (a.mesh*o.far) a.horizon :=
    le_trans (mul_le_mul_left _ (le_trans (le_trans win.andE₁ win.andE₂)
      (le_trans (le_add_left _ _) (le_add_right _ _)))) clock.andE₂.andE₁
  exact unit_of_prime_test S t w.M D r v z A C _ _ hd hf net rate pay hm
    (w.orbit.source_volume_rate S t D a.mesh a.horizon hm hl)

theorem measured_of_peak_rate {b : ZT 1}
    (rate : Γ ⊢[PRAAx] under (zabs (numeratorOf (w.poolPeak S t D)))
      (denominatorOf (w.poolPeak S t D)) (w.measuredScale S t D) b)
    (pay : Γ ⊢[PRAAx] w.measuredBalance S t D b) :
    Γ ⊢[PRAAx] w.orbit.directVolumeTest S t D (w.orbit.sourceVolume S t D) :=
  w.direct_of_peak S t D orbit (w.measured_source_power S t D left sources large div bounds orbit rate pay)

#print axioms measured_source_power
#print axioms measured_of_peak_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
