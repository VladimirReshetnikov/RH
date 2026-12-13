import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomRates

/-! Use the ordinary scheduled estimates at the actual mesh and horizon.
The quotient defining the number of translates gives the index bound,
and the discriminant comparison supplies the common jet gap. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (totalPlaceCount cutoffWithPlaces)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalAmountReserve (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalJoinNearBound (loss baseLogNum baseLogDen rankFraction translateCount)
open TerminalLocalHeight (Budget)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt jets amount)
open TerminalRateSchedule (price)
open TerminalRateVolumeBalance (estimates indexAt)
open SpreadGreedyScalar (translates)

variable {Γ : List (Fm PTm 1)}

theorem greedy_index (s : Inputs) (t B v d : PTm 1) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (indexAt s t B v d) (num 3*v*loss s cutoffCoordinate t B) := by
  let x := cutoffCoordinate
  have count : Γ ⊢[PRAAx] translateCount s x t B (translates s x t B v d) d v :=
    SpreadSelectionCount.step_count_le v d (baseLogNum s x t B) (baseLogDen s x t B) hd
      (factorial_positive _)
  exact EffectiveIndexPayment.index_charge_pay (translates s x t B v d) d v _ _ _ _ count

theorem scheduled_net (s : Inputs) (t B I demand N r v d P₀ u : PTm 1)
    (b : Budget) (arch W : ZT 1)
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (hd : Γ ⊢[PRAAx] le one d) (rv : Γ ⊢[PRAAx] le r v)
    (fit : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t I
    let z := data s x t B p
    let fee := price s x t B p I demand N
    let M := fee.mesh
    let L := fee.horizon
    let D := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let H := jet M L E (periodAt s x t I M L) (x*z.base)
    let U := allUnits z (column M L) z.far (var 0)
    (Γ ⊢[PRAAx] estimates s t B I M L r v d b u) →
    (Γ ⊢[PRAAx] measured D (fact L) (fact z.far) P₀ r z.lifts z.rank U u b arch W) →
    (Γ ⊢[PRAAx] originalNet E (fact L) D z.lifts (totalPlaceCount x) H (x*z.base)
      (logNum M (fact L) p) (fact z.far*P₀) r v (level s x t B) (loss s x t B) arch W) := by
  intro x p z fee M L D E H U rates pay
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have clock := TerminalGainArchSharedClock.paid s x t I (succ demand) N
    sources.andE₁ sources.andE₂ places
  have gap := TerminalRateDirection.at_discriminant s x t B I M L left sources.andE₁ sources.andE₂
    large div hB bounds clock.andE₁ clock.andE₂.andE₁
  exact original_of_rates b u r v z.far z.base (level s x t B) (loss s x t B) (indexAt s t B v d)
    D E (fact L) (fact z.far) z.lifts (x*z.base) z.rank (totalPlaceCount x) H (jets s x t B I M L)
    (logNum M (fact L) p) (amount s x t B I M L) U P₀ arch W rv fit (greedy_index s t B v d hd)
    gap.andE₁ rates pay

#print axioms greedy_index
#print axioms scheduled_net

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
