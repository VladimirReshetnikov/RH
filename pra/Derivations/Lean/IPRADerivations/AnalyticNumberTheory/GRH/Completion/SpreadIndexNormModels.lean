import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCommonPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormHeights

/-! # Scalar comparison with the common power determined by the models

Use the same input for the local operators and the global norm chart.
Its prime extent depends only on the sample. The two relative degrees
on that range determine the clearing power for both height estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open TerminalIndexNorm (gramTests)
open TerminalLatticeSample (fixed)
open SignedPrimeHeight (indexed)
open TerminalRateHeckeBudget (NormInputs ReservedParts pairs)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (rankFraction translateCount)
open TerminalLatticeSample (Margins fieldInput liveEntries dimensions grid estimates frameChecks)
open TerminalRateAccount (rates)
open TerminalRateHeckeBudget (reserveChart)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)
open TerminalTraceGram (Data)
open TerminalRateLevel (normalize)
open TerminalLongFormBudget (rankFactor)
open TerminalRateHeckeBudget (projectedCost)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t M seed : PTm 1)

theorem scalar11_of_models (a : Data 1) (L r τ s : PTm 1) (A : Arch)
    (d : NormInputs) (q₁ q₂ : PTm 1) (I : ReservedParts) (Z : PTm 2) (u w : ZB)
    (b : Margins) (J V u₀ i j l : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase S cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase S cutoffCoordinate t) (num 11)))
    (norm : Γ ⊢[PRAAx] zle A.volume (ZT.ofNat zero) ⋏ zle A.gamma (ZT.ofNat zero))
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r a.columns)
    (frac : Γ ⊢[PRAAx] rankFraction S cutoffCoordinate t r a.columns)
    (count : Γ ⊢[PRAAx] translateCount S cutoffCoordinate t M τ s a.columns) :
    let x := cutoffCoordinate
    let D := normalize S x seed
    let p := level S x t D
    let o := data S x t M p
    let K := denominator S x t M
    let a₀ := fixed a L r
    let N := (normChart o one τ s r a₀).extent o
    let P := d.power N
    let R := d.models N
    let z := normChart o P τ s r a₀
    let W := R.extra S t M o z a.columns I
    let y := reserveChart z W
    let f := rates A K a.columns
    (Γ ⊢[PRAAx] fieldInput a L r) → (Γ ⊢[PRAAx] liveEntries a L r j l) →
    (Γ ⊢[PRAAx] dimensions a r f) → (Γ ⊢[PRAAx] le (grid a L r f b) u₀) →
    (Γ ⊢[PRAAx] estimates a L r f b u₀) → (Γ ⊢[PRAAx] frameChecks a L r b J V u₀ i) →
    (Γ ⊢[PRAAx] gramTests o τ s r a₀ N) →
    (Γ ⊢[PRAAx] projectedCost S t M D r y A) →
    (Γ ⊢[PRAAx] zle A.short (ZT.ofNat (rankFactor o.far o.base*TerminalAmountReserve.level S x t M))) →
    (Γ ⊢[PRAAx] le d.F.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le d.H.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] d.U.L.energies Z u w I.cost o.lifts d.U.u K (var 0)) →
    (Γ ⊢[PRAAx] d.U.L.tailTests o.lifts d.U.u N) →
    (Γ ⊢[PRAAx] d.tests a₀ q₁ q₂ o.lifts N I.rows) →
    (indexed Γ o.lifts ⊢[PRAAx] R.prices S t M D r z a.columns I) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x D p o K a₀ N P R z W y f field live dims hu upper frame gram cov short
    countF countH energy tail tests prices
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have bounds := TerminalRateLevel.bounds S x t seed sources.andE₁ sources.andE₂ places
  have power := d.power_positive (Γ := Γ) N
  have obs : Γ ⊢[PRAAx] R.measurements S t M D r a₀ P τ s q₁ q₂ I Z u w :=
    .andI countF (.andI countH (.andI energy (.andI tail
      (d.on_chart a₀ o τ s r q₁ q₂ I.rows tests))))
  have paid := R.heights_of_models S t M D r a₀ P τ s q₁ q₂ I Z u w A left right sources large div hM
    bounds (le_trans rank.andE₁ rank.andE₂) field.andE₁ power hq hp qwin pwin norm obs prices
  exact scalar11_of_gram S t M seed a L r P τ s A W b J V u₀ i j l left right sources large div hM
    power rank frac count field live dims hu upper frame gram cov short paid

#print axioms scalar11_of_models

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
