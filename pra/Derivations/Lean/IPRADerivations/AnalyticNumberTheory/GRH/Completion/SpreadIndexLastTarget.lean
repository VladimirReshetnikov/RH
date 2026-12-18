import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexResidualTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeLastClock

/-! # Single scalar comparison for the paired stack

Both stack estimates are now unindexed. The volume comparison uses
the largest dyadic exponent and the two explicit plane multiplicities.
No lift index occurs in either estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne)
open TerminalIndexNorm (Stacks gammaRatio volumeRatio)
open TerminalLatticeSample (fixed unitData unitArch withUnitEntry)
open SignedPrimeHeight (auxiliaryTest)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open FinalLevelPlaceCount (cofinal_count_bounds)
open TerminalGainArchSharedClock (meshAt horizonAt)
open TerminalRateHeckeBudget.PriceInputs (clockInput lastClock residual_of_last)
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

theorem scalar11_of_last (O₀ : OrbitWitness)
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
    let k := pairs o.lifts (auxiliaryRank x)
    let d := AggregateInputs.uniform Q scalarOne zero q₁ q₂ k k F.columns o.lifts a₀.degree N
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
    let price := clockInput y o r K
    let mesh := meshAt S x t price
    let horizon := horizonAt S x t D price N
    (Γ ⊢[PRAAx] lastClock S t M D z Q k F.columns q₁ q₂ X Y₀ mesh horizon a₀.degree N) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x q₁ q₂ D O M r τ s U H F L₀ tail p o K a L a₀ T G Q N k d P R z I₀ I₁ I W y c v A fill b f u₀ orbit field
    sides regular cols
    ratios aux price mesh horizon comp
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have six : Γ ⊢[PRAAx] dvd (num 6) S.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have count := cofinal_count_bounds S x t places sources.andE₁.andE₁ six
  have budget := residual_of_last S t M D z Q k F.columns q₁ q₂ X Y₀ mesh horizon a₀.degree N
    count.andE₁ comp
  exact scalar11_of_residual S t seed O₀ T₀ C i X Y₀ left right sources large div
    odd classes sizes hg hn hi conj orbit field sides regular cols ratios aux budget

#print axioms scalar11_of_last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
