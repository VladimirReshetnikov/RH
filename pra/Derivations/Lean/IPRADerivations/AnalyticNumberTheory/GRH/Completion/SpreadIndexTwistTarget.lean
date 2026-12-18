import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrimes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPairedGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePlaneBalance

/-! # Compute the orbit grid and projection costs from the polynomial and local data -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open TerminalIndexNorm (Stacks gammaRatio volumeRatio)
open TerminalLatticeSample (fixed unitData unitArch withUnitEntry)
open SignedPrimeHeight (indexed atIndex)
open TerminalRateHeckeBudget (CyclicInputs LocalField PriceInputs FlatRows pairs localChart)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLatticeSample (fieldInput unitLoss unitHeight unitMesh earlierDenominator
  coefficientRank computedDual preliminary)
open TerminalRateAccount (rates margins)
open TerminalRateHeckeBudget (reserveChart)
open TerminalRateClearing (denominator)
open TerminalRateLevel (normalize)
open TerminalRateHeckeBudget (classBound)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t seed : PTm 1)

theorem scalar11_of_paired_orbit (O₀ : OrbitWitness)
    (T₀ : Stacks) (d : CyclicInputs) (E : LocalField)
    (I₀ : PriceInputs) (B : FlatRows) (Z : PTm 2) (u w : ZB)
    (C i X Y₀ : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (odd : Γ ⊢[PRAAx] classBound X cutoffCoordinate)
    (classes : Γ ⊢[PRAAx] classBound Y₀ cutoffCoordinate)
    (sizes : Γ ⊢[PRAAx] le one O₀.profile.rows ⋏ le one O₀.profile.classes)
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
    let P := E.power N
    let R := (d.inputs E a₀ N).models N
    let z := localChart o P τ s r a₀ G Q
    let X₀ := I₀.withBalance B S t M D z F.columns q₁ q₂ X Y₀
    let J₀ := X₀.withPlane S t M D z q₁ q₂ X Y₀
    let I₁ := J₀.withFlat B S t M D z q₁ q₂
    let I := I₁.reserved S t M D q₁ q₂
    let W := R.extra S t M o z F.columns I
    let y := reserveChart z W
    let c := orbitAllowance S t M D r y
    let v := shortAllowance S t M D
    let A := unitArch c v
    let fill := O.fillingCap
    let b := margins A K F.columns fill
    let f := rates A K F.columns
    let Y := O₀.selectedBasis S t D
    let P₀ := computedDual a L r
    let j := preliminary a L r fill P₀ C
    let U₀ := earlierDenominator a L r j i
    let u₀ := unitMesh O₀.profile O₀.frame.cut C r Y b U₀ f + j
    (Γ ⊢[PRAAx] O₀.orbitData S t D) → (Γ ⊢[PRAAx] fieldInput O₀.profile O₀.frame.cut r) →
    (Γ ⊢[PRAAx] O.initialSides S t D u₀ K c v) → (Γ ⊢[PRAAx] coefficientRank a L r) →
    (Γ ⊢[PRAAx] T₀.tests a₀ o r U H N) →
    (Γ ⊢[PRAAx] le d.F.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le d.H.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] d.U.L.energies Z u w I.cost o.lifts d.U.u K (var 0)) →
    (Γ ⊢[PRAAx] d.U.L.tailTests o.lifts d.U.u N) →
    (Γ ⊢[PRAAx] d.tests E a₀ G Q q₁ q₂ o.lifts N I.rows) →
    let n := atIndex (quo o.rank two)
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ n
    (Δ ⊢[PRAAx] I₀.balanceTest B R S t M D r z F.columns q₁ q₂ X Y₀) →
    (Λ ⊢[PRAAx] J₀.flatNormTests B R S t M D r z F.columns q₁ q₂) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x q₁ q₂ D O M r τ s U H F L₀ tail p o K a L a₀ T G Q N P R z X₀ J₀ I₁ I W y c v A fill b f Y P₀ j U₀ u₀ orbit field
    sides regular cols
    countF countH energy tailTests tests n Δ Λ comp norm
  have pairBounds := level_primes S x t left sources large div
  have hq : Γ ⊢[PRAAx] le two q₁ := pairBounds.andE₁.andE₁.andE₁
  have hp : Γ ⊢[PRAAx] le two q₂ := pairBounds.andE₁.andE₂.andE₁
  have qwin := pairBounds.andE₂.andE₁.andE₁.andE₂
  have pwin := pairBounds.andE₂.andE₁.andE₂.andE₂
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  let J := unitLoss O₀.profile b
  let V := unitHeight O₀.profile O₀.frame.cut C r Y b U₀
  have bounds := TerminalRateLevel.bounds S x t seed sources.andE₁ sources.andE₂ places
  have rank := (O.selection_with_graph S t D left sources large div bounds orbit).andE₁.andE₂.andE₂
  have arch := allowances S t M D r y left sources.andE₁ places
  have h := O₀.paired_grid S t D C r (O₀.paired_rank S t D C) f b i
    hi hn sizes.andE₁ sizes.andE₂ orbit rank field O.filling_cap conj regular
  have hM : Γ ⊢[PRAAx] le one M := orbit.andE₁.andE₁
  have cmp := I₀.comparison_of_balance B R S t M D r z F.columns q₁ q₂ X Y₀ hq hp comp
  have price := X₀.prices_of_plane B R S t M D r z F.columns q₁ q₂ X Y₀
    left right sources large div hM field.andE₁ bounds hq hp qwin pwin odd classes cmp norm
  let W₁ := O.peakMass S t D
  let R₀ := O.response S t D K c
  have hK := (TerminalRateClearing.exact_scale S x t M sources.andE₁ sources.andE₂ places hM).andE₁
  have upper := O.sides_of_initial S t D u₀ K c v hK rank.andE₁ sides
  exact scalar11_of_twists S t seed O c v T₀ d E q₁ q₂ I
    Z u w fill J V u₀ i R₀ W₁ left right
    sources large div hq hp qwin pwin sizes orbit h.1 h.2.1 upper h.2.2 cols arch.1 arch.2.1
    countF countH energy tailTests tests price

#print axioms scalar11_of_paired_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
