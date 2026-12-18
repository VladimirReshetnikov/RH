import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleDimensions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexResidualTarget

/-! # The scalar target with the filling and supplemental packets installed

Full coefficient rank forces positive row, class, coordinate
and group sizes. Only the two projected response estimates remain
from the polynomial tables once the pivot ranks and sizes are supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalSourceFamilyTable (columns)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne)
open TerminalIndexNorm (Stacks gammaRatio volumeRatio)
open TerminalLatticeSample (fixed unitData unitArch withUnitEntry)
open SignedPrimeHeight (indexed auxiliaryTest)
open TerminalGainArchSharedClock (meshAt horizonAt)
open TerminalRateHeckeBudget.PriceInputs (clockInput residualClock unit_clock)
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

theorem OrbitWitness.paired_dimensions (w : OrbitWitness) (D C : PTm 1)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D) :
    let O := w.pairedOrbit S t D C
    let r := w.selectedRank S t D
    let a := unitData (O.twistBasis S t D) O.frame.cut
    let L := withUnitEntry (O.twistBasis S t D) O.frame.cut (O.twistSegment S t D)
    (Γ ⊢[PRAAx] le one r ⋏ le r w.profile.columns) →
    (Γ ⊢[PRAAx] fieldInput w.profile w.frame.cut r) →
    (Γ ⊢[PRAAx] coefficientRank a L r) →
    (Γ ⊢[PRAAx] (le one w.profile.rows ⋏ le one w.profile.classes) ⋏
      le one w.profile.coordinates ⋏ le one w.profile.group) := by
  intro O r a L hr field regular
  have src := TerminalLatticeSample.source_of_field w.profile w.frame.cut r field
  have support := w.support_positive S t D orbit hr.andE₁
  exact TerminalLatticeSample.coefficient_dimensions a L r _ src support hr
    (RationalEntryHeight.all_entries a.filling a.rows a.coordinates) regular

theorem scalar11_of_source (w : OrbitWitness) (L₁ A₁ B₁ P₁ m : PTm 1)
    (T₀ : Stacks)
    (C i X Y₀ : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (odd : Γ ⊢[PRAAx] classBound X cutoffCoordinate)
    (classes : Γ ⊢[PRAAx] classBound Y₀ cutoffCoordinate)
    (hi : Γ ⊢[PRAAx] lt i w.profile.degree)
    (conj : Γ ⊢[PRAAx] TerminalLatticeSample.Pairing.certified w.profile.generator C
      w.profile.degree i) :
    let x := cutoffCoordinate
    let q₁ := firstLevelPrime S x t
    let q₂ := secondLevelPrime S x t
    let D := normalize S x seed
    let O₀ := w.sourceOrbit L₁ A₁ B₁ P₁ m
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
    let s₀ := w.src
    let width := SpreadColumnBasis.width (cellDiagram s₀.shape s₀.rows s₀.cell)
      (columns s₀.shape)*w.profile.classes
    (Γ ⊢[PRAAx] w.orbitData S t D) → (Γ ⊢[PRAAx] fieldInput O₀.profile O₀.frame.cut r) →
    (Γ ⊢[PRAAx] le s₀.size o.base) → (Γ ⊢[PRAAx] le s₀.box (o.far*(x*o.base))) →
    (Γ ⊢[PRAAx] r ≐ rank A₁ F.columns m) →
    (Γ ⊢[PRAAx] rank (transpose B₁ F.columns width) width F.columns ≐ F.columns) →
    (Γ ⊢[PRAAx] O.responseSides S t D u₀ K (O.diagramRate S t D y)) →
    (Γ ⊢[PRAAx] coefficientRank a L r) →
    (Γ ⊢[PRAAx] T₀.tests a₀ o r U H N) →
    (Γ ⊢[PRAAx] T.live a₀ N) →
    (Γ ⊢[PRAAx] auxiliaryTest G q₁ q₂ k a₀.degree N) →
    let Δ := indexed Γ o.lifts
    let price := clockInput y o r K
    let mesh := meshAt S x t price
    let horizon := horizonAt S x t D price N
    (Δ ⊢[PRAAx] residualClock S t M D z Q k F.columns q₁ q₂ X Y₀ mesh horizon a₀.degree N) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x q₁ q₂ D O₀ O M r τ s U H F L₀ tail p o K a L a₀ T G Q N k d P R z I₀ I₁ I W y c v A fill b f u₀
    s₀ width orbit field size box first full responses regular cols
    ratios aux Δ price mesh horizon comp
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have placeBound := (places_at S x t M p sources.andE₁ sources.andE₂ places).andE₂
  have bounds := TerminalRateLevel.bounds S x t seed sources.andE₁ sources.andE₂ places
  have hr := (w.selection_with_graph S t D left sources large div bounds orbit).andE₁.andE₂.andE₂
  have dims := O₀.paired_dimensions S t D C orbit hr field regular
  have sides := w.source_sides L₁ A₁ B₁ P₁ m S t D u₀ C _ right sources places orbit dims.andE₂.andE₂ first
    placeBound size box full responses
  exact scalar11_of_residual S t seed O₀ T₀ C i X Y₀ left right sources large div
    odd classes dims.andE₁ dims.andE₂.andE₂ dims.andE₂.andE₁ hi conj orbit field sides regular cols ratios aux comp

#print axioms OrbitWitness.paired_dimensions
#print axioms scalar11_of_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
