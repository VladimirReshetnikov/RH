import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAggregateBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormHeights

/-! # The two height estimates from aggregate valuation bounds

The finite rows and the normalized archimedean ratios can be supplied
directly. The size reserve on the lift rows is automatic and both
estimates still use the same mesh as for algebraic level models. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (scalarFactors regular_of_scalarFactors)
open LeanProofs.IPRA.Analysis.RationalFinitePart (family factors_of_integral)
open LeanProofs.IPRA.Analysis.RationalProductValues (regular)
open LeanProofs.IPRA.Analysis.RationalLiftCompression (Lift)
open SpreadRamifiedIndex (normChart lifts_large)
open NearRowsCofinal (cutoffCoordinate)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalProductValues (pairedOrder)
open SignedPrimeHeight (NormList indexed)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff)
open TerminalJoinNearBound (loss)
open TerminalRateExactFees (Arch)
open TerminalRateAccount (schedule)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount jets)

variable {Γ : List (Fm PTm 1)}


namespace NormModels

variable (d : NormModels) (s : Inputs) (t B D r : PTm 1)

def aggregate (o : SourceData) (z : Chart) (v q₁ q₂ : PTm 1) (R : ZB) (M : PTm 2) (u : PTm 1) :=
  SignedPrimeHeight.aggregateBounds (algebraicFamily s cutoffCoordinate t B z) (volumeRow z)
    (gammaRow z) R M u q₁ q₂ d.F.count d.H.count v o.lifts z.clearing (z.extent o)

/-- Use the reserved chart for the common clock but only the original
lift rows for the signed comparison. -/
def weighted (z : Chart) (v : PTm 1) (I : ReservedParts) :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let y := reserveChart z (d.extra s t B o z v I)
  (d.inverse s t B z I).weighted s x t B D r v y

private theorem weighted_iff (z : Chart) (v : PTm 1) (I : ReservedParts) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let y := reserveChart z (d.extra s t B o z v I)
    let A := (d.inverse s t B z I).padRows I.reserve
    (Γ ⊢[PRAAx] d.weighted s t B D r z v I) ↔ (Γ ⊢[PRAAx] A.weighted s x t B D r v y) := by
  intro x o y A
  let p := level s x t D
  let c := schedule s x t B p D r y
  have e := ZT.toZ_eq (SignedPrimePadding.reserve_sum (Γ := Γ) I.rows
    (SignedPrimePadding.constant I.reserve) one (column c.mesh c.horizon)
    o.lifts (z.extent o) (var 0))
  constructor <;> intro h
  · exact SignedPrimeHeight.mono h (le_refl _) (LeanProofs.IPRA.Analysis.PolynomialBisection.zle_congr
      e.symm rfl (le_refl _)) (le_refl _)
  · exact SignedPrimeHeight.mono h (le_refl _) (LeanProofs.IPRA.Analysis.PolynomialBisection.zle_congr
      e rfl (le_refl _)) (le_refl _)

theorem weighted_of_prices (z : Chart) (v : PTm 1) (I : ReservedParts)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate)) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    (indexed Γ o.lifts ⊢[PRAAx] d.prices s t B D r z v I) →
    (Γ ⊢[PRAAx] d.weighted s t B D r z v I) := by
  intro x o price
  let y := reserveChart z (d.extra s t B o z v I)
  let A := (d.inverse s t B z I).padRows I.reserve
  exact (weighted_iff d s t B D r z v I).mpr (weighted_of_parts s x t B D r v y A
    left right sources.andE₁ sources.andE₂ large div hB bounds price)

theorem heights_of_weighted (z : Chart) (v q₁ q₂ : PTm 1) (I : ReservedParts)
    (A : Arch) (M : PTm 2) (u : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (hv : Γ ⊢[PRAAx] le one v) (degree : Γ ⊢[PRAAx] le one z.degree)
    (power : Γ ⊢[PRAAx] le one z.power)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (norm : Γ ⊢[PRAAx] zle A.volume (ZT.ofNat zero) ⋏ zle A.gamma (ZT.ofNat zero)) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let y := reserveChart z (d.extra s t B o z v I)
    let K := denominator s x t B
    (Γ ⊢[PRAAx] le d.F.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le d.H.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] scalarFactors (family M) I.cost o.lifts (pairT (z.extent o) u) K (var 0)) →
    (Γ ⊢[PRAAx] d.aggregate s t B o z v q₁ q₂ I.rows M u) →
    (Γ ⊢[PRAAx] d.weighted s t B D r z v I) →
    (Γ ⊢[PRAAx] heights s t B D r v y A) := by
  intro x o y K fsize hsize lift localData price
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  let p := level s x t D
  let c := schedule s x t B p D r y
  let E := levelPower (fullCount s.leftModulus x)
  let G := algebraicFamily s x t B z
  let A₀ := (d.inverse s t B z I).padRows I.reserve
  have first := slot_inputs s x t B p E c.mesh c.horizon d.F.count q₁ q₂ z d.U.ratios
    sources.andE₁ sources.andE₂ high hB hq hp qwin pwin fsize
  have second := slot_inputs s x t B p E c.mesh c.horizon d.H.count q₁ q₂ z d.U.ratios
    sources.andE₁ sources.andE₂ high hB hq hp qwin pwin hsize
  let R := d.U.ratios.fixed (pairedOrder q₁ q₂ (num 4))
  let g := R.auxiliary d.H.count
  unfold aggregate at localData
  have paid := SignedPrimeHeight.aggregate_reserve (SignedPrimePadding.constant I.reserve) localData
  have actual := (weighted_iff d s t B D r z v I).mp price
  exact joint_of_weighted s x t B D r v z A₀ A R M u G d.H.count g left right
    sources.andE₁ sources.andE₂ large hB hv degree power norm first.andE₁ actual
    first.andE₂.andE₁ first.andE₂.andE₂ lift paid.andE₁ second.andE₁ second.andE₂.andE₁
    second.andE₂.andE₂ paid.andE₂

theorem heights_of_bounds (z : Chart) (v q₁ q₂ : PTm 1) (I : ReservedParts)
    (A : Arch) (M : PTm 2) (u : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hv : Γ ⊢[PRAAx] le one v) (degree : Γ ⊢[PRAAx] le one z.degree)
    (power : Γ ⊢[PRAAx] le one z.power)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (norm : Γ ⊢[PRAAx] zle A.volume (ZT.ofNat zero) ⋏ zle A.gamma (ZT.ofNat zero)) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let y := reserveChart z (d.extra s t B o z v I)
    let K := denominator s x t B
    (Γ ⊢[PRAAx] le d.F.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le d.H.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] scalarFactors (family M) I.cost o.lifts (pairT (z.extent o) u) K (var 0)) →
    (Γ ⊢[PRAAx] d.aggregate s t B o z v q₁ q₂ I.rows M u) →
    (indexed Γ o.lifts ⊢[PRAAx] d.prices s t B D r z v I) →
    (Γ ⊢[PRAAx] heights s t B D r v y A) := by
  intro x o y K fsize hsize lift localData price
  have paid := d.weighted_of_prices s t B D r z v I left right sources large div hB bounds price
  exact d.heights_of_weighted s t B D r z v q₁ q₂ I A M u left right sources large hB hv
    degree power hq hp qwin pwin norm fsize hsize lift localData paid

theorem aggregate_of_comparisons (a : Data 1) (G V : PTm 2)
    (P τ h q₁ q₂ : PTm 1) (R : ZB)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (degree : Γ ⊢[PRAAx] le one a.degree)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11))) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let z := localChart o P τ h r a G V
    (Γ ⊢[PRAAx] le d.F.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] regular d.U.L.factor o.lifts d.U.u) →
    (Γ ⊢[PRAAx] d.comparisonsAt a P q₁ q₂ o.lifts (z.extent o) G V R) →
    (Γ ⊢[PRAAx] d.aggregate s t B o z a.columnCount q₁ q₂ R d.U.L.factor d.U.u) := by
  intro x p o z fsize live tests
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hm : Γ ⊢[PRAAx] le two o.lifts := le_trans (by ipra_le!) (lifts_large s x t high)
  have levels := d.U.levels_of_charged d.X d.Y hm tests.andE₁
  have first := NormList.matrices_at d.U degree hq hp levels
  have second := NormList.square_slots_at degree tests.andE₂
  let W := d.U.forLevels d.X d.Y
  have cost := slot_inputs s x t B p one one one d.F.count q₁ q₂ z d.U.ratios
    sources.andE₁ sources.andE₂ high hB hq hp qwin pwin fsize
  exact W.aggregate_of_slots (K := denominator s x t B) (J := monus (farCutoff s x t) two)
    d.F.evaluation d.H.evaluation d.F.action d.H.action d.F.exponents d.H.exponents
    hq hp cost.andE₂.andE₁ live first second

#print axioms weighted_of_prices
#print axioms heights_of_weighted
#print axioms heights_of_bounds
#print axioms aggregate_of_comparisons

end NormModels
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
