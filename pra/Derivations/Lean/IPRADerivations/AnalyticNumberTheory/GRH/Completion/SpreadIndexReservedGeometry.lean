import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeReservedSample

/-! # Read the geometry on a mesh reserved for a comparison table

Only the mesh used to price the index and the signed volume changes.
The reading uses the same determinant, translates and precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (translateCount)
open TerminalLatticeSample (charges countedAllowance rateReading)
open TerminalRateAccount (chart rates precision geometry countedVolumeBalance chain_of_counted_volume
  of_counted_chain demand)
open TerminalRateHeckeBudget (reserveChart reserved_cofinal)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateExactFees (Arch)
open TerminalTraceGram (Data)
open TerminalRateSelected (limit selected)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t M D : PTm 1)

def signedRows (o : TerminalOriginalPrimeExponent.SourceData) (P τ s : PTm 1)
    (basis : PTm 2) (g u : ZB) : TerminalLatticeSample.SignedRows :=
  ⟨P,basis,TerminalIndexTable.table o P (τ*s),g,u⟩

theorem reading_of_signed_geometry (a : Data 1) (L r P τ s : PTm 1) (basis : PTm 2) (g u : ZB) (A : Arch) (W : ZB)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (hm : Γ ⊢[PRAAx] le one a.degree) (hp : Γ ⊢[PRAAx] le one P)
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r a.columns)
    (count : Γ ⊢[PRAAx] translateCount S cutoffCoordinate t M τ s a.columns) :
    let x := cutoffCoordinate
    let p := level S x t D
    let o := data S x t M p
    let K := denominator S x t M
    let rows := signedRows o P τ s basis g u
    let z := (rows.input a L r).chart r
    (Γ ⊢[PRAAx] geometry S t M D r a.columns (reserveChart z W) A) →
    (Γ ⊢[PRAAx] le one K ⋏ charges o s s ⋏
      rows.observation a L r (rates A K a.columns) o K (precision z o r K)
        (countedAllowance S x t M r a.columns s τ zero zero zero)) := by
  intro x p o K rows z pay
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have orig : Γ ⊢[PRAAx] dvd (num 18480) S.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have win := (selected S x t M D sources.andE₁ sources.andE₂ large orig div
    bounds.andE₁ bounds.andE₂).andE₂.andE₂.andE₂
  let y := reserveChart z W
  have idx := counted_fee_at S t M D a L r P τ s a.columns zero zero (demand y o r K)
    left right sources large div hM bounds hm hp count
  have volume : Γ ⊢[PRAAx] countedVolumeBalance S t M D r a.columns τ s y A :=
    .andI pay idx.andE₂.andE₁
  have chain := chain_of_counted_volume M D r a.columns τ s y A
    left right sources large div hM bounds rank volume
  have paid := of_counted_chain S t M D r a.columns τ s y A left sources large div hM bounds chain
  exact .andI (exact_scale S x t M sources.andE₁ sources.andE₂ places hM).andE₁
    (.andI idx.andE₁ (TerminalRateHeckeBudget.signed_reserved_cofinal S x t M p D r τ s a L rows
      A W left right sources places hM win hm hp paid))

theorem reading_of_reserved_geometry (a : Data 1) (L r P τ s : PTm 1) (g u : PTm 2) (A : Arch) (W : ZB)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (hm : Γ ⊢[PRAAx] le one a.degree) (hp : Γ ⊢[PRAAx] le one P)
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r a.columns)
    (count : Γ ⊢[PRAAx] translateCount S cutoffCoordinate t M τ s a.columns) :
    let x := cutoffCoordinate
    let p := level S x t D
    let o := data S x t M p
    let K := denominator S x t M
    let z := chart a L r o P τ s s g u
    (Γ ⊢[PRAAx] geometry S t M D r a.columns (reserveChart z W) A) →
    (Γ ⊢[PRAAx] le one K ⋏ charges o s s ⋏
      rateReading a L r (rates A K a.columns) o P τ s s g u K (precision z o r K)
        (countedAllowance S x t M r a.columns s τ zero zero zero)) :=
  reading_of_signed_geometry S t M D a L r P τ s zero (ZB.ofNat g) (ZB.ofNat u) A W
    left right sources large div hM bounds hm hp rank count

#print axioms reading_of_signed_geometry
#print axioms reading_of_reserved_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
