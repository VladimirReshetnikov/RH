import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAggregateTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeUniformInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeClockBudget

/-! # The paired scalar target with an equal share for every lift

The full pair count is available on both sides. Choose the power and
lift rows from the volume ratio. Only the unscaled auxiliary valuation
bound and a weighted comparison remain for the two heights. The latter
uses the actual mesh and horizon of the enlarged chart. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open TerminalIndexNorm (Stacks gammaRatio volumeRatio)
open TerminalLatticeSample (fixed unitData unitArch withUnitEntry)
open SignedPrimeHeight (indexed auxiliaryTest liftPower_positive)
open TerminalGainArchSharedClock (meshAt horizonAt)
open TerminalRateHeckeBudget.PriceInputs (clockInput)
open TerminalRateHeckeBudget (AggregateInputs pairs localChart)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLatticeSample (fieldInput coefficientRank grid)
open TerminalRateAccount (rates margins)
open TerminalRateHeckeBudget (reserveChart)
open TerminalRateClearing (denominator)
open TerminalRateLevel (normalize)
open TerminalRateHeckeBudget (classBound)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t seed : PTm 1)

theorem scalar11_of_uniform_rows (O₀ : OrbitWitness)
    (T₀ : Stacks)
    (C i X Y₀ : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (odd : Γ ⊢[PRAAx] classBound X cutoffCoordinate)
    (classes : Γ ⊢[PRAAx] classBound Y₀ cutoffCoordinate)
    (sizes : Γ ⊢[PRAAx] le one O₀.profile.rows ⋏ le one O₀.profile.classes)
    (hg : Γ ⊢[PRAAx] le one O₀.profile.group)
    (hn : Γ ⊢[PRAAx] le one O₀.profile.coordinates)
    (hi : Γ ⊢[PRAAx] lt i O₀.profile.degree)
    (conj : Γ ⊢[PRAAx] TerminalLatticeSample.Pairing.certified O₀.profile.generator C
      O₀.profile.degree i) :
    let x := cutoffCoordinate
    let q₁ := firstLevelPrime S x t
    let q₂ := secondLevelPrime S x t
    let D := normalize S x seed
    let O := O₀.pairedOrbit S t D C
    let M := O.M
    let r := O.selectedRank S t D
    let τ := O.scheduledSteps S t D
    let s := O.maps.width
    let U := O.selectedW S t D
    let H := O.maps.rows
    let F := O.twistBasis S t D
    let L₀ := O.frame.cut
    let tail := O.twistSegment S t D
    let p := level S x t D
    let o := data S x t M p
    let K := denominator S x t M
    let a := unitData F L₀
    let L := withUnitEntry F L₀ tail
    let a₀ := fixed a L r
    let T := T₀.build a₀
    let G := gammaRatio a₀ T.gamma
    let Q := volumeRatio a₀ T.volume
    let N := (localChart o one τ s r a₀ G Q).extent o
    ∀ (Z : PTm 2) (u : PTm 1),
    let k := pairs o.lifts (auxiliaryRank x)
    let d := AggregateInputs.uniform Q Z u q₁ q₂ k k F.columns o.lifts a₀.degree N
    let P := d.P
    let R := d.models
    let z := localChart o P τ s r a₀ G Q
    let I₀ := d.prices N K
    let I₁ := I₀.withScheduled R S t M D r z F.columns q₁ q₂ X Y₀
    let I := I₁.envelope S t M D q₁ q₂
    let W := R.extra S t M o z F.columns I
    let y := reserveChart z W
    let c := orbitAllowance S t M D r y
    let v := shortAllowance S t M D
    let A := unitArch c v
    let fill := O.fillingCap
    let b := margins A K F.columns fill
    let f := rates A K F.columns
    let u₀ := grid a L r f b
    (Γ ⊢[PRAAx] O₀.orbitData S t D) → (Γ ⊢[PRAAx] fieldInput O₀.profile O₀.frame.cut r) →
    (Γ ⊢[PRAAx] O.polynomialSides S t D u₀ K v (O.diagramRate S t D y)) → (Γ ⊢[PRAAx] coefficientRank a L r) →
    (Γ ⊢[PRAAx] T₀.tests a₀ o r U H N) →
    (Γ ⊢[PRAAx] T.live a₀ N) →
    (Γ ⊢[PRAAx] auxiliaryTest G q₁ q₂ k a₀.degree N) →
    let Δ := indexed Γ o.lifts
    let price := clockInput y o r K
    let mesh := meshAt S x t price
    let horizon := horizonAt S x t D price N
    (Δ ⊢[PRAAx] I₀.clockBudget S t M D z F.columns q₁ q₂ X Y₀ mesh horizon) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x q₁ q₂ D O M r τ s U H F L₀ tail p o K a L a₀ T G Q N Z u k d P R z I₀ I₁ I W y c v A fill b f u₀ orbit field
    sides regular cols
    ratios aux Δ price mesh horizon comp
  have pairBounds := level_primes S x t left sources large div
  have hq : Γ ⊢[PRAAx] le two q₁ := pairBounds.andE₁.andE₁.andE₁
  have hp : Γ ⊢[PRAAx] le two q₂ := pairBounds.andE₁.andE₂.andE₁
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hm : Γ ⊢[PRAAx] le one o.lifts := le_trans (Common.one_le_succ (num 9)) (lifts_large S x t places)
  have power : Γ ⊢[PRAAx] le one P := liftPower_positive N hm
  have tests : Γ ⊢[PRAAx] d.tests S t M o z F.columns q₁ q₂ I.rows :=
    AggregateInputs.uniform_tests S t M o τ s r a₀ G Q Z u q₁ q₂ k k F.columns
      field.andE₁ hq hp aux
  have budget : Δ ⊢[PRAAx] I₀.scheduledTest R S t M D r z F.columns q₁ q₂ X Y₀ :=
    I₀.scheduled_of_clock R S t M D r z F.columns q₁ q₂ X Y₀ comp
  exact scalar11_of_paired_bounds S t seed O₀ T₀ C i X Y₀ left right sources large div
    odd classes sizes hg hn hi conj d orbit field sides regular cols (le_refl k) (le_refl k)
    power ratios tests budget

#print axioms scalar11_of_uniform_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
