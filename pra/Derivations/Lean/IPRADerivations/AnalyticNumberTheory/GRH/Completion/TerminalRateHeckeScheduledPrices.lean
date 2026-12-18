import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePlaneBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDyadicSchedule

/-! # One inequality after choosing the plane and the dyadic norm

Reserve a mesh-independent upper bound for the norm digits. The mesh
depends only on this reserve and the original rows. Once the mesh is
fixed we compute the least dyadic numerator and pay for its actual
value in the signed comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 41000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Projection Scale atIndex at_index indexed pairDigits
  prime_combine prime_refl prime_trans of_balanced balancedBudget realAt row)
open TerminalDeterminantProduct (units)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)} (I : PriceInputs) (d : NormModels)
  (s : Inputs) (t B D r : PTm 1) (z : Chart) (v q₁ q₂ O J : PTm 1)

def envelope : ReservedParts :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let X := FlatRows.sizeLimit s x q₁ q₂ (length o.places) o.base (offWeight x o.far o.base)
  { I.reserved s t B D q₁ q₂ with
    reserve := digits s x t B p + pairDigits o.lifts (quo o.rank two) X }

def scheduledRows : FlatRows :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let R := I.envelope s t B D q₁ q₂
  let y := reserveChart z (d.extra s t B o z v R)
  let c := schedule s x t B p D r y
  let E := levelPower (fullCount s.leftModulus x)
  let S := scale o z (denominator s x t B) E c.mesh c.horizon
  FlatRows.dyadicRows s x q₁ q₂ S (length o.places) o.base (offWeight x o.far o.base)
    (fact o.far) c.mesh c.horizon (periodAt s x t D c.mesh c.horizon) E

def withScheduled : PriceInputs :=
  let A := I.scheduledRows d s t B D r z v q₁ q₂
  let J₀ := I.withBalance A s t B D z v q₁ q₂ O J
  let P := J₀.withPlane s t B D z q₁ q₂ O J
  P.withFlat A s t B D z q₁ q₂

def scheduledTest :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let A := I.scheduledRows d s t B D r z v q₁ q₂
  let R := I.envelope s t B D q₁ q₂
  let y := reserveChart z (d.extra s t B o z v R)
  let c := schedule s x t B p D r y
  let K := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact o.far*E*fact c.horizon
  let S := (scale o z K E c.mesh c.horizon).index
  let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
  let f := planeColumns A s t B D z q₁ q₂ O J
  balancedBudget S (realAt I.cost) (row I.rows one) f (atIndex v)
    (ZT.ofNat (atIndex v*(num 3*arch (atIndex T) (atIndex o.placeCount)
      (atIndex o.lifts) (atIndex o.base)+atIndex (auxiliaryRank x)*atIndex β)))

theorem prices_of_scheduled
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
    let L := I.withScheduled d s t B D r z v q₁ q₂ O J
    (Δ ⊢[PRAAx] I.scheduledTest d s t B D r z v q₁ q₂ O J) →
    (Δ ⊢[PRAAx] d.prices s t B D r z v (L.envelope s t B D q₁ q₂)) := by
  intro x o Δ L h
  let p := level s x t D
  let n := atIndex (quo o.rank two)
  let Λ := indexed Δ n
  let y := reserveChart z (d.extra s t B o z v (I.envelope s t B D q₁ q₂))
  let c := schedule s x t B p D r y
  let E := levelPower (fullCount s.leftModulus x)
  let S := scale o z (denominator s x t B) E c.mesh c.horizon
  let H := L.norm.flat s x q₁ q₂
  let R := two*(S.index.index.U*S.index.index.F)
  let F := algebraicFamily s x t B z
  let A := I.scheduledRows d s t B D r z v q₁ q₂
  let X := FlatRows.sizeLimit s x q₁ q₂ (length o.places) o.base (offWeight x o.far o.base)
  let Q := windowCharge s t B D z q₁ q₂ O J
  let Z := digits s x t B p
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have ext : Γ ⊢[PRAAx] lt one S.N := by
    change Γ ⊢[PRAAx] lt one (z.extent o)
    unfold Chart.extent TerminalSourceCredit.count TerminalNewtonSource.extra
    ipra_le!
  have hn : Δ ⊢[PRAAx] lt one S.index.N := by
    simpa only [Δ,Scale.index,atIndex,scalarAt,subst_lt,one,PTm.subst_succ,PTm.subst_zero]
      using at_index o.lifts ext
  have range : Λ ⊢[PRAAx] le one S.index.index.N := by
    simpa only [Λ,Scale.index,atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero]
      using at_index n (le_of_lt hn)
  have plane := I.tests_of_plane s t B D z q₁ q₂ O J right sources.andE₁ sources.andE₂
    high hB hq hp qwin pwin odd classes
  have pair := Projection.repeated_units S.index n Q (atIndex (atIndex (fact o.far)))
    (atIndex (pred (two*atIndex Z))) (sndB (sndB (units o))) hn
    (window_reference_positive s t B D z q₁ q₂ hq hp)
  have norm := FlatRows.scheduled_size_and_tests s x t B D r y z q₁ q₂ left right
    sources large div hB bounds hq hp
  have read := L.norm.supported_readings s x t q₁ q₂ o.lifts (quo o.rank two) S
    (length o.places) o.base (offWeight x o.far o.base) (fact o.far) c.mesh c.horizon
    (periodAt s x t D c.mesh c.horizon) E R sources.andE₁ sources.andE₂ high hq hp qwin pwin range
    norm.andE₂
  have b := of_balanced h
  have e := (I.plane_columns A s t B D z q₁ q₂ O J hq hp).andE₁
  have finite := prime_trans b.andE₂.andE₂ (prime_combine (atIndex v) (prime_refl _ _) e)
  exact measured_parts s x t B D r v z F F d.F.count d.H.count L.norm L.projection L.offset
    L.auxValue L.ramValue L.scaleLeft L.scaleRight L.imageBound H (succ R) (pred S.index.index.N)
    L.norm.mainNum X L.compare L.charges L.cost L.rows left right sources.andE₁ sources.andE₂
    large div hB degree bounds hq hp qwin pwin plane.andE₁ norm.andE₁ read plane.andE₂.andE₁
    plane.andE₂.andE₂ pair.andE₁ pair.andE₂ b.andE₁ b.andE₂.andE₁ finite

#print axioms prices_of_scheduled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
