import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSignedGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeGeometry

/-! # Cutoff comparison with the two signed height estimates

Keep the local action tests on the original chart. The three global
estimates use the same reserved chart. Normalization of the level
supplies the lower and upper guards automatically. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (rankFraction translateCount)
open TerminalLatticeSample (Margins fieldInput liveEntries dimensions grid estimates frameChecks
  admissible fixed ranks_on_grid)
open TerminalRateAccount (rates)
open TerminalRateHeckeBudget (reserveChart)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)
open TerminalTraceGram (Data)
open TerminalRateLevel (normalize)
open TerminalLongFormBudget (rankFactor)
open TerminalRateHeckeBudget (heights projectedCost geometry_of_heights)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t M seed : PTm 1)

theorem scalar11_of_ranked_heights (a : Data 1) (L r P τ s : PTm 1) (basis : PTm 2) (g u : ZB) (A : Arch) (W : ZB)
    (b : Margins) (u₀ : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le one P)
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r a.columns)
    (frac : Γ ⊢[PRAAx] rankFraction S cutoffCoordinate t r a.columns)
    (count : Γ ⊢[PRAAx] translateCount S cutoffCoordinate t M τ s a.columns) :
    let x := cutoffCoordinate
    let D := normalize S x seed
    let p := level S x t D
    let o := data S x t M p
    let K := denominator S x t M
    let rows := signedRows o P τ s basis g u
    let z := (rows.input a L r).chart r
    let y := reserveChart z W
    let f := rates A K a.columns
    (Γ ⊢[PRAAx] admissible a) → (Γ ⊢[PRAAx] (fixed a L r).full r) →
    (Γ ⊢[PRAAx] dimensions a r f) → (Γ ⊢[PRAAx] le (grid a L r f b) u₀) →
    (Γ ⊢[PRAAx] estimates a L r f b u₀) →
    TerminalLatticeSample.PlaceProof Γ o (rows.input a L r) r →
    (Γ ⊢[PRAAx] projectedCost S t M D r y A) →
    (Γ ⊢[PRAAx] zle A.short (ZT.ofNat (rankFactor o.far o.base*TerminalAmountReserve.level S x t M))) →
    (Γ ⊢[PRAAx] heights S t M D r a.columns y A) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x D p o K rows z y f ha full dims hu upper localData cov short paid
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have bounds := TerminalRateLevel.bounds S x t seed sources.andE₁ sources.andE₂ places
  have geom := geometry_of_heights S t M seed r a.columns y A
    left right sources large div hM rfl cov short paid
  exact scalar11_of_ranked_geometry S t M D a L r P τ s basis g u A W b u₀
    left right sources large div hM bounds hp rank frac count
    ha full dims hu upper localData geom

theorem scalar11_of_signed_heights (a : Data 1) (L r P τ s : PTm 1) (basis : PTm 2) (g u : ZB) (A : Arch) (W : ZB)
    (b : Margins) (J V u₀ i j l : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le one P)
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r a.columns)
    (frac : Γ ⊢[PRAAx] rankFraction S cutoffCoordinate t r a.columns)
    (count : Γ ⊢[PRAAx] translateCount S cutoffCoordinate t M τ s a.columns) :
    let x := cutoffCoordinate
    let D := normalize S x seed
    let p := level S x t D
    let o := data S x t M p
    let K := denominator S x t M
    let rows := signedRows o P τ s basis g u
    let z := (rows.input a L r).chart r
    let y := reserveChart z W
    let f := rates A K a.columns
    (Γ ⊢[PRAAx] fieldInput a L r) → (Γ ⊢[PRAAx] liveEntries a L r j l) →
    (Γ ⊢[PRAAx] dimensions a r f) → (Γ ⊢[PRAAx] le (grid a L r f b) u₀) →
    (Γ ⊢[PRAAx] estimates a L r f b u₀) → (Γ ⊢[PRAAx] frameChecks a L r b J V u₀ i) →
    TerminalLatticeSample.PlaceProof Γ o (rows.input a L r) r →
    (Γ ⊢[PRAAx] projectedCost S t M D r y A) →
    (Γ ⊢[PRAAx] zle A.short (ZT.ofNat (rankFactor o.far o.base*TerminalAmountReserve.level S x t M))) →
    (Γ ⊢[PRAAx] heights S t M D r a.columns y A) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x D p o K rows z y f field live dims hu upper frame localData cov short paid
  have v := ranks_on_grid a L r f b J V u₀ i j l field live dims upper frame
  exact scalar11_of_ranked_heights S t M seed a L r P τ s basis g u A W b u₀
    left right sources large div hM hp rank frac count
    v.andE₁ v.andE₂ dims hu upper localData cov short paid

#print axioms scalar11_of_ranked_heights
#print axioms scalar11_of_signed_heights

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
