import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrimes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPairedGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexDiagramSides

/-! # Compare one polynomial response and the two aggregate valuations -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (scalarFactors)
open LeanProofs.IPRA.Analysis.RationalFinitePart (family)
open TerminalIndexNorm (Stacks gammaRatio volumeRatio)
open TerminalLatticeSample (fixed unitData unitArch withUnitEntry)
open SignedPrimeHeight (indexed)
open TerminalRateHeckeBudget (AggregateInputs ReservedParts pairs localChart)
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

theorem scalar11_of_paired_weighted (O₀ : OrbitWitness)
    (T₀ : Stacks)
    (C i : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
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
    ∀ (d : AggregateInputs) (I : ReservedParts),
    let P := d.P
    let R := d.models
    let z := localChart o P τ s r a₀ G Q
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
    (Γ ⊢[PRAAx] le d.f (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le d.h (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le one P) → (Γ ⊢[PRAAx] T.live a₀ N) →
    (Γ ⊢[PRAAx] d.tests S t M o z F.columns q₁ q₂ I.rows) →
    (Γ ⊢[PRAAx] scalarFactors (family d.M) I.cost o.lifts (pairT N d.u) K (var 0)) →
    (Γ ⊢[PRAAx] R.weighted S t M D r z F.columns I) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x q₁ q₂ D O M r τ s U H F L₀ tail p o K a L a₀ T G Q N d I P R z W y c v A fill b f u₀ orbit field
    sides regular cols
    countF countH power ratios tests lift price
  have pairBounds := level_primes S x t left sources large div
  have hq : Γ ⊢[PRAAx] le two q₁ := pairBounds.andE₁.andE₁.andE₁
  have hp : Γ ⊢[PRAAx] le two q₂ := pairBounds.andE₁.andE₂.andE₁
  have qwin := pairBounds.andE₂.andE₁.andE₁.andE₂
  have pwin := pairBounds.andE₂.andE₁.andE₂.andE₂
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have bounds := TerminalRateLevel.bounds S x t seed sources.andE₁ sources.andE₂ places
  have rank := (O.selection_with_graph S t D left sources large div bounds orbit).andE₁.andE₂.andE₂
  have arch := allowances S t M D r y left sources.andE₁ places
  have h := O₀.paired_full S t D C r (O₀.paired_rank S t D C) f b i
    hi hn sizes.andE₁ sizes.andE₂ orbit rank field O.filling_cap conj regular
  have hM : Γ ⊢[PRAAx] le one M := orbit.andE₁.andE₁
  let W₁ := O.peakMass S t D
  let R₀ := O.response S t D K c
  have hK := (TerminalRateClearing.exact_scale S x t M sources.andE₁ sources.andE₂ places hM).andE₁
  have initial := O.initial_of_single S t D u₀ y left sources.andE₁ places orbit rank sizes.andE₂ hg hK sides
  have upper := O.sides_of_initial S t D u₀ K c v hK rank.andE₁ initial
  exact scalar11_of_weighted S t seed O c v T₀ d q₁ q₂ I
    fill u₀ R₀ W₁ left right
    sources large div hq hp qwin pwin sizes orbit h.andE₁ (le_refl _) upper h.andE₂ cols arch.1 arch.2.1
    countF countH lift power ratios tests price

theorem scalar11_of_paired_bounds (O₀ : OrbitWitness)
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
    ∀ d : AggregateInputs,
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
    (Γ ⊢[PRAAx] le d.f (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le d.h (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le one P) → (Γ ⊢[PRAAx] T.live a₀ N) →
    (Γ ⊢[PRAAx] d.tests S t M o z F.columns q₁ q₂ I.rows) →
    let Δ := indexed Γ o.lifts
    (Δ ⊢[PRAAx] I₀.scheduledTest R S t M D r z F.columns q₁ q₂ X Y₀) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x q₁ q₂ D O M r τ s U H F L₀ tail p o K a L a₀ T G Q N d P R z I₀ I₁ I W y c v A fill b f u₀ orbit field
    sides regular cols
    countF countH power ratios tests Δ comp
  have pairBounds := level_primes S x t left sources large div
  have hq : Γ ⊢[PRAAx] le two q₁ := pairBounds.andE₁.andE₁.andE₁
  have hp : Γ ⊢[PRAAx] le two q₂ := pairBounds.andE₁.andE₂.andE₁
  have qwin := pairBounds.andE₂.andE₁.andE₁.andE₂
  have pwin := pairBounds.andE₂.andE₁.andE₂.andE₂
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have bounds := TerminalRateLevel.bounds S x t seed sources.andE₁ sources.andE₂ places
  have hM : Γ ⊢[PRAAx] le one M := orbit.andE₁.andE₁
  have price := I₀.prices_of_scheduled R S t M D r z F.columns q₁ q₂ X Y₀
    left right sources large div hM field.andE₁ bounds hq hp qwin pwin odd classes comp
  have hK := (TerminalRateClearing.exact_scale S x t M sources.andE₁ sources.andE₂ places hM).andE₁
  have lift := d.log o.lifts N K hK
  have paid := R.weighted_of_prices S t M D r z F.columns I left right sources large div hM bounds price
  exact scalar11_of_paired_weighted S t seed O₀ T₀ C i left right sources large div
    sizes hg hn hi conj d I orbit field sides regular cols countF countH power ratios tests lift paid

#print axioms scalar11_of_paired_weighted
#print axioms scalar11_of_paired_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
