import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateChainSurplus

/-! Pay the aggregate exponent with the selected exceptional level. The source mesh is fixed by the uncorrected prime table alone. -/

set_option autoImplicit false
set_option maxHeartbeats 2110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate scalarAtCutoff)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalAmountReserve (level error)
open TerminalCompletionNormHeight (completionHeightDifference)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainRounding (floor floor_bounds)
open TerminalGainWeight (column)
open TerminalJoinNearBound (charge loss)
open TerminalLongFormBudget (completionCost)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)
open TerminalRateVolumeCancellation (comparison)
open TerminalRateVolumeReserve (retained)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchActualPrice (horizonDemand)
open TerminalSourceCredit (count)
open TerminalSourceGain (mesh)
open TerminalRateResidual (allowance)
open TerminalRateSchedule (price window)
open TerminalRateChainBalance (margin)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)}

variable (s : Inputs) (t B I r v τ : PTm 1)

theorem settled (A N : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I)))
    (hr : Γ ⊢[PRAAx] le one r) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t I
    let fee := price s x t B p I A N
    Γ ⊢[PRAAx] TerminalRateChainBalance.test s t B I fee.mesh fee.horizon r
      (volume s t B I fee.mesh fee.horizon r v τ) (allowance s x t B r v τ one) zero := by
  intro x p fee
  let M := fee.mesh
  let L := fee.horizon
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let H := jet M L E (periodAt s x t I M L) (x*z.base)
  let U := allUnits z (column M L) z.far (var 0)
  have places := large
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have clock := TerminalGainArchSharedClock.paid s x t I (succ A) N sources.andE₁ sources.andE₂ places
  have reserve := TerminalRateVolumeReserve.cofinal s x t B r right sources.andE₁ sources.andE₂ places hB hr
  have hM : Γ ⊢[PRAAx] le one M := le_trans (Common.one_le_succ A) clock.andE₂.andE₂.andE₁
  have horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t I) L := clock.andE₂.andE₁
  have fit : Γ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L :=
    le_trans (mul_le_mul_left M (le_trans (le_add_left _ _) (le_add_right _ _))) horizon
  have pay := TerminalRateVolumeLog.cofinal s x t B p M L right sources.andE₁ sources.andE₂
    places six hB hM win fit
  have hf : Γ ⊢[PRAAx] le one f := CenteredGeometricPrimeModelGuard.totient_positive _
    (SpreadWeightLogNear.far_cutoff_guards s x t sources.andE₁ sources.andE₂ places).andE₂.andE₁
  exact TerminalRateVolumeFees.settle z r (level s x t B) (denominator s x t B) (retained s x t B)
    E M L f (totalPlaceCount x) H U _ _ (comparison_at s t B I M L r v τ hf)
    reserve pay.andE₁ pay.andE₂.andE₁ pay.andE₂.andE₂

theorem checked (A N : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I)))
    (hr : Γ ⊢[PRAAx] le one r) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t I
    let fee := price s x t B p I A N
    let u := volume s t B I fee.mesh fee.horizon r v τ
    Γ ⊢[PRAAx] TerminalSourceMeshPrice.check (data s x t B p) r (denominator s x t B) one
      fee.divisor fee.mesh fee.horizon u (target s t B r v τ one) fee.gain := by
  intro x p fee u
  let M := fee.mesh
  let L := fee.horizon
  let g := allowance s x t B r v τ one
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have zeroMargin := settled s t B I r v τ A N left right sources places hB win hr
  have pay := TerminalRateChainBalance.test_of_zero s t B I M L r (margin s x t B I M L) u g zeroMargin
  have dir := TerminalRateChainBalance.reduce s t B I A N r u g (margin s x t B I M L)
    left sources large div hB bounds (le_refl _) pay
  have arch := TerminalRateDirectionBalance.reduce s t B I A N r u g left sources large div hB bounds dir
  have levelPay := TerminalRateArchSchedule.reduce s t B I A N r u g left sources large div hB bounds arch
  exact TerminalRateResidual.residual s x t B p M L r v τ one u right sources.andE₁ sources.andE₂
    places hB levelPay

def priceAtLevel :=
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let fee := schedule s t B p I r
  volume s t B I fee.mesh fee.horizon r v τ

def testAt (observed : ZT 1) :=
  let p := TerminalGainArchCofinal.level s cutoffCoordinate t I
  estimate s t B p r observed

def test := testAt s t B I r (priceAtLevel s t B I r v τ)

/-- The table and denominator stay fixed while the permissible exponent grows. -/
def testWithRoom (k : ℕ) :=
  testAt s t B I r (increased s t B r (priceAtLevel s t B I r v τ) k)

theorem at_level_price (observed : ZT 1) (k : ℕ)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I)))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] TerminalJoinNearBound.rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] TerminalJoinNearBound.translateCount s cutoffCoordinate t B τ one v)
    (bound : Γ ⊢[PRAAx] testAt s t B I r observed)
    (allow : Γ ⊢[PRAAx] zle observed (increased s t B r (priceAtLevel s t B I r v τ) k)) :
    Γ ⊢[PRAAx] scalarPrice s t B k := by
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let N := count z
  let A := mesh z r N (denominator s x t B)
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  exact at_source_with_room s t B p I r v τ _ observed k left right sources places hB win hr fit
    rank steps bound allow
    (checked s t B I r v τ A N left right sources large div hB bounds win hr)

theorem at_level_with_room (k : ℕ)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I)))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] TerminalJoinNearBound.rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] TerminalJoinNearBound.translateCount s cutoffCoordinate t B τ one v)
    (bound : Γ ⊢[PRAAx] testWithRoom s t B I r v τ k) :
    Γ ⊢[PRAAx] scalarPrice s t B k :=
  at_level_price s t B I r v τ _ k left right sources large div hB bounds win hr fit rank
    steps bound (IntOrder.zle_refl _)

theorem at_level_ten
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I)))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] TerminalJoinNearBound.rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] TerminalJoinNearBound.translateCount s cutoffCoordinate t B τ one v)
    (bound : Γ ⊢[PRAAx] test s t B I r v τ) :
    Γ ⊢[PRAAx] scalarAtCutoff s t B := by
  refine at_level_price s t B I r v τ _ 1 left right sources large div hB bounds win hr fit rank
    steps bound ?_
  exact le_increased _ _ _ _ _ _

#print axioms at_level_price
#print axioms at_level_with_room

theorem at_level
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I)))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] TerminalJoinNearBound.rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] TerminalJoinNearBound.translateCount s cutoffCoordinate t B τ one v)
    (bound : Γ ⊢[PRAAx] test s t B I r v τ) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t B := by
  exact ScalarElevenCofinal.scalar11_of_scalar s t B
    (at_level_ten s t B I r v τ left right sources
      large div hB bounds win hr fit rank steps bound)

#print axioms settled
#print axioms checked
#print axioms at_level_ten
#print axioms at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
