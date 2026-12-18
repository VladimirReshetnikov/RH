import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexReservedGeometry

/-! # The cutoff comparison with signed determinant rows

The sample uses one basis and one signed table for the local tests
and the volume estimate. Reserving mesh space leaves this observation
unchanged. This lets negative volume entries contribute to the
cutoff inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 15500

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
  admissible fixed ranks_on_grid scalar11_of_ranked_rows)
open TerminalRateAccount (rates precision geometry)
open TerminalRateHeckeBudget (reserveChart)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)
open TerminalTraceGram (Data)
open TerminalRateSelected (limit)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t M D : PTm 1)

theorem scalar11_of_ranked_geometry (a : Data 1) (L r P τ s : PTm 1) (basis : PTm 2) (g u : ZB) (A : Arch) (W : ZB)
    (b : Margins) (u₀ : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (hp : Γ ⊢[PRAAx] le one P)
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r a.columns)
    (frac : Γ ⊢[PRAAx] rankFraction S cutoffCoordinate t r a.columns)
    (count : Γ ⊢[PRAAx] translateCount S cutoffCoordinate t M τ s a.columns) :
    let x := cutoffCoordinate
    let p := level S x t D
    let o := data S x t M p
    let K := denominator S x t M
    let rows := signedRows o P τ s basis g u
    let z := (rows.input a L r).chart r
    let f := rates A K a.columns
    (Γ ⊢[PRAAx] admissible a) → (Γ ⊢[PRAAx] (fixed a L r).full r) →
    (Γ ⊢[PRAAx] dimensions a r f) → (Γ ⊢[PRAAx] le (grid a L r f b) u₀) →
    (Γ ⊢[PRAAx] estimates a L r f b u₀) →
    TerminalLatticeSample.PlaceProof Γ o (rows.input a L r) r →
    (Γ ⊢[PRAAx] geometry S t M D r a.columns (reserveChart z W) A) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x p o K rows z f ha full dims hu upper localData geom
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have paid := reading_of_signed_geometry S t M D a L r P τ s basis g u A W
    left right sources large div hM bounds ha.andE₁ hp rank count geom
  exact scalar11_of_ranked_rows S t M r a.columns s τ zero zero zero a L f b u₀ o
    rows K (precision z o r K) sources.andE₁ sources.andE₂ places hM hp paid.andE₁
    rank.andE₁ rank.andE₂ frac count ha full dims hu upper localData paid.andE₂.andE₂

theorem scalar11_of_signed_geometry (a : Data 1) (L r P τ s : PTm 1) (basis : PTm 2) (g u : ZB) (A : Arch) (W : ZB)
    (b : Margins) (J V u₀ i j l : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (hp : Γ ⊢[PRAAx] le one P)
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r a.columns)
    (frac : Γ ⊢[PRAAx] rankFraction S cutoffCoordinate t r a.columns)
    (count : Γ ⊢[PRAAx] translateCount S cutoffCoordinate t M τ s a.columns) :
    let x := cutoffCoordinate
    let p := level S x t D
    let o := data S x t M p
    let K := denominator S x t M
    let rows := signedRows o P τ s basis g u
    let z := (rows.input a L r).chart r
    let f := rates A K a.columns
    (Γ ⊢[PRAAx] fieldInput a L r) → (Γ ⊢[PRAAx] liveEntries a L r j l) →
    (Γ ⊢[PRAAx] dimensions a r f) → (Γ ⊢[PRAAx] le (grid a L r f b) u₀) →
    (Γ ⊢[PRAAx] estimates a L r f b u₀) → (Γ ⊢[PRAAx] frameChecks a L r b J V u₀ i) →
    TerminalLatticeSample.PlaceProof Γ o (rows.input a L r) r →
    (Γ ⊢[PRAAx] geometry S t M D r a.columns (reserveChart z W) A) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x p o K rows z f field live dims hu upper frame localData geom
  have v := ranks_on_grid a L r f b J V u₀ i j l field live dims upper frame
  exact scalar11_of_ranked_geometry S t M D a L r P τ s basis g u A W b u₀
    left right sources large div hM bounds hp rank frac count
    v.andE₁ v.andE₂ dims hu upper localData geom

#print axioms scalar11_of_ranked_geometry
#print axioms scalar11_of_signed_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
