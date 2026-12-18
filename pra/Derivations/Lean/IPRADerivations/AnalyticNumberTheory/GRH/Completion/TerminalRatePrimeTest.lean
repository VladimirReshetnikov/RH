import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRatePrimeCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceSplit
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmFloorBound

/-! A sufficient test for a repeated column bound and the source
volume. The comparison is made at the actual mesh, after cancelling
the all-unit place sum and the selected part of the jet gap. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column mask)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Chart)
open TerminalLongFormBudget (completionCost)
open TerminalOriginalGainTranspose (classOne allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount periodAt)

open GammaEulerMesh (factorial_positive)
open RationalLogarithmRate (under fits_shifted_floor primeWeight)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalSourceGain (primeSum split_prime_sum)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (t B D r v : PTm 1) (z : Chart)

def primeTest (b : ZT 1) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let a := schedule s x t B p D r z
  let M := a.mesh
  let L := a.horizon
  let F := fact L
  let E := levelPower (fullCount s.leftModulus x)
  let ℓ := TerminalAmountReserve.level s x t B
  primeBalance (denominator s x t B) (fact o.far) E F r v o.lifts o.rank (totalPlaceCount x)
    (jet M L E (periodAt s x t D M L) (x*o.base)) (x*o.base) (logNum M F p)
    (amount s x t B D M L) ℓ (loss s x t B) (completionCost o.far o.base ℓ r v)
    M z.auxiliary (classOne o (column M L) o.far (var 0)) (primeSum o mask) b

def primeScale :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let a := schedule s x t B p D r z
  fact o.far*(a.mesh*fact a.horizon)

theorem unit_of_prime_test (A C V : PTm 1) (b : ZT 1)
    (hd : Γ ⊢[PRAAx] le one (denominator s cutoffCoordinate t B))
    (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus cutoffCoordinate))
    (net : Γ ⊢[PRAAx] ZT.eq (geometryAllowance s t B D r v z).available
      (residualAllowance s t B D r v z))
    (cap : Γ ⊢[PRAAx] under A C (primeScale s t B D r z) b)
    (pay : Γ ⊢[PRAAx] primeTest s t B D r v z b) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let a := schedule s x t B p D r z
    let d := primeScale s t B D r z
    (Γ ⊢[PRAAx] le one a.mesh) →
    (Γ ⊢[PRAAx] under (zabs (numeratorOf V)) (denominatorOf V) d
      (ZT.ofNat (r*o.lifts*primeSum o (primeWeight a.mesh a.horizon)))) →
    (Γ ⊢[PRAAx] (geometryAllowance s t B D r v z).unitTest
      (denominator s x t B) z.auxiliary (pw A r) (pw C r) V) := by
  intro x p o a d hm volume
  have hD : Γ ⊢[PRAAx] le one d := Common.one_le_mul _ _ (factorial_positive _)
    (Common.one_le_mul _ _ hm (factorial_positive _))
  have pair := RationalLogarithmRate.product hD (RationalLogarithmRate.power r hD cap) volume
  have split := split_prime_sum o a.mesh a.horizon (Γ := Γ) (factorial_positive _)
  let M := a.mesh
  let L := a.horizon
  let ℓ := TerminalAmountReserve.level s x t B
  let K := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  refine fits_shifted_floor (u := succ (two+two+z.auxiliary*(two+two))) hD hd
    (geometry_allowance_positive s t B D r v z hf) pair ?_
  exact cancel_units K (fact o.far) E (fact L) r v o.lifts o.rank (totalPlaceCount x)
    (jet M L E (periodAt s x t D M L) (x*o.base)) (x*o.base) (logNum M (fact L) p)
    (allUnits o (column M L) o.far (var 0)) (amount s x t B D M L)
    ℓ (loss s x t B) (completionCost o.far o.base ℓ r v) M z.auxiliary
    (classOne o (column M L) o.far (var 0)) (primeSum o mask) (primeSum o (primeWeight M L))
    b _ split net pay

#print axioms unit_of_prime_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
