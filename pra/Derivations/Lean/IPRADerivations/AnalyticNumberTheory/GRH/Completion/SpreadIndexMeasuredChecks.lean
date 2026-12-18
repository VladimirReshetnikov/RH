import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimeChecks

/-! # The remaining product test on a regular orbit

The measured unit packets discharge the entire determinant interface
from the orbit and a single scalar price. The ordinary source guards
supply the place count, denominator and cutoff estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (placePeriod)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionBounded (valid_source)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalRateClearing (exact_scale)
open TerminalRateSelected (limit)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

theorem direct_checked
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (price : Γ ⊢[PRAAx] w.orbit.directProduct S t D) :
    Γ ⊢[PRAAx] (w.orbit.directFinal S t D).checks S t D := by
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hM := orbit.andE₁.andE₁
  have hd := (exact_scale S cutoffCoordinate t w.M sources.andE₁ sources.andE₂ places hM).andE₁
  have hf : Γ ⊢[PRAAx] le one (fullCount S.leftModulus cutoffCoordinate) := by
    refine CenteredGeometricPrimeModelGuard.totient_positive (conductor _ _) ?_
    unfold conductor
    exact Common.one_le_mul _ _ sources.andE₁.andE₁ (by ipra_pos using [placePeriod])
  have ok := valid_source S t w.M (level S cutoffCoordinate t D) left sources places hM
  have hr := w.orbit.rank_bounds S t D left sources large div bounds orbit
  have frame := w.orbit.direct_trace S t D hd hr (w.measured_full S t D orbit)
  have localTests := w.measured_places S t D (w.orbit.directOrder S t D) ok orbit hr
  have pay := w.orbit.direct_geometry S t D hf hd orbit.andE₁.andE₂.andE₁ price
  exact .andI orbit.andE₁ (.andI orbit.andE₂.andE₁ (.andI orbit.andE₂.andE₂
    (.andI frame (.andI localTests pay))))

#print axioms direct_checked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
