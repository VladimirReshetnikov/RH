import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatPrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeWindowPlane

/-! # Two scalar comparisons suffice for the plane model

The flat norm test accounts for the numerator, denominator and support.
The other comparison bounds the original rows by the realized fees.
The image, both pairing tests, both ramified allowances and the
multiplier bound are constructed here. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 41000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FactorialSupport (ratioBelow)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (atPair Projection atIndex at_index indexed)
open TerminalDeterminantProduct (units)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)} (I : PriceInputs) (A : FlatRows) (d : NormModels)
  (s : Inputs) (t B D r : PTm 1) (z : Chart) (v q₁ q₂ O J : PTm 1)

def flatNormTests :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let R := (I.withFlat A s t B D z q₁ q₂).reserved s t B D q₁ q₂
  let y := reserveChart z (d.extra s t B o z v R)
  let c := schedule s x t B p D r y
  let E := levelPower (fullCount s.leftModulus x)
  let S := scale o z (denominator s x t B) E c.mesh c.horizon
  A.comparisonWith s x q₁ q₂ S (length o.places) o.base (offWeight x o.far o.base)
    (fact o.far) c.mesh c.horizon (periodAt s x t D c.mesh c.horizon) E
    (ratioBelow (atPair (succ A.numerator)) (atPair (succ A.denominator)) (FlatRows.idx (z.extent o)))

theorem flatPairs_of_plane
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let P := I.withPlane s t B D z q₁ q₂ O J
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ (atIndex (quo o.rank two))
    (Λ ⊢[PRAAx] P.flatNormTests A d s t B D r z v q₁ q₂) →
    (Λ ⊢[PRAAx] P.flatSupportedPairs A d s t B D r z v q₁ q₂) := by
  intro x p o P Δ Λ norm
  let Q := windowCharge s t B D z q₁ q₂ O J
  let Z := digits s x t B p
  let n := atIndex (quo o.rank two)
  let S := scale o z one one one one
  have high : Γ ⊢[PRAAx] lt one (z.extent o) := by
    unfold Chart.extent TerminalSourceCredit.count TerminalNewtonSource.extra
    ipra_le!
  have hn : Δ ⊢[PRAAx] lt one (atIndex (z.extent o)) := by
    simpa only [Δ,atIndex,scalarAt,subst_lt,one,PTm.subst_succ,PTm.subst_zero] using at_index o.lifts high
  exact .andI norm (Projection.repeated_units S.index n Q (atIndex (atIndex (fact o.far)))
    (atIndex (pred (two*atIndex Z))) (sndB (sndB (units o))) hn
    (window_reference_positive s t B D z q₁ q₂ hq hp))

theorem prices_of_plane
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (degree : Γ ⊢[PRAAx] le one z.degree)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (odd : Γ ⊢[PRAAx] classBound O cutoffCoordinate)
    (classes : Γ ⊢[PRAAx] classBound J cutoffCoordinate) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ (atIndex (quo o.rank two))
    let P := I.withPlane s t B D z q₁ q₂ O J
    let F := P.withFlat A s t B D z q₁ q₂
    (Δ ⊢[PRAAx] F.comparisonTests d s t B D r z v q₁ q₂) →
    (Λ ⊢[PRAAx] P.flatNormTests A d s t B D r z v q₁ q₂) →
    (Δ ⊢[PRAAx] d.prices s t B D r z v (F.reserved s t B D q₁ q₂)) := by
  intro x o Δ Λ P F comp norm
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have flat := I.flatPairs_of_plane A d s t B D r z v q₁ q₂ O J hq hp norm
  have pair := P.supportedPairs_of_flat A d s t B D r z v q₁ q₂ left right sources places hB hq hp flat
  have test := (I.withFlat A s t B D z q₁ q₂).allowanceTests_of_plane d s t B D r z v q₁ q₂ O J
    right sources.andE₁ sources.andE₂ places hB hq hp qwin pwin odd classes comp
  exact F.prices_of_allowances d s t B D r z v q₁ q₂ left right sources large div hB degree
    bounds hq hp qwin pwin test pair

#print axioms flatPairs_of_plane
#print axioms prices_of_plane

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
