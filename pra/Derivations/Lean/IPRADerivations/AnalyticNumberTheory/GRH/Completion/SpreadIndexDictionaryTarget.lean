import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWeightedTarget

/-! # The scalar comparison from a template and a list of short columns

For each class use one template for all selected translates.
Read the remaining columns from the integer coefficient table.
The list of indices needs no rank or range proof. Full rank of
the actual polynomial coefficient system remains essential. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalSourceFamilyTable (columns)
open TerminalIndexNorm (Stacks gammaRatio volumeRatio)
open TerminalLatticeSample (fixed unitData unitArch withUnitEntry)
open SignedPrimeHeight (auxiliaryTest)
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
open TerminalRateAccount (schedule)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t seed : PTm 1)

theorem scalar11_of_dictionary (w : OrbitWitness) (L₁ T₁ I₁ : PTm 1)
    (T₀ : Stacks)
    (C i : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hi : Γ ⊢[PRAAx] lt i w.profile.degree)
    (conj : Γ ⊢[PRAAx] TerminalLatticeSample.Pairing.certified w.profile.generator C
      w.profile.degree i) :
    let x := cutoffCoordinate
    let q₁ := firstLevelPrime S x t
    let q₂ := secondLevelPrime S x t
    let D := normalize S x seed
    let r := w.selectedRank S t D
    let s₀ := w.src
    let width := SpreadColumnBasis.width (cellDiagram s₀.shape s₀.rows s₀.cell)
      (columns s₀.shape)*w.profile.classes
    let Z₀ := TerminalLatticeSample.sourceBook s₀.shape s₀.rows s₀.cell L₁ w.profile.classes w.profile.group
    let Q₀ := ColumnDictionary.assemble T₁ I₁ Z₀ w.profile.classes w.profile.columns r width
    let O₀ := w.bookOrbit L₁ Q₀
    let O := O₀.pairedOrbit S t D C
    let M := O.M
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
    ∀ (Z : PTm 2) (u extra : PTm 1),
    let k := pairs o.lifts (auxiliaryRank x)
    let d := AggregateInputs.uniform Q Z u q₁ q₂ k k F.columns o.lifts a₀.degree N
    let P := d.P
    let R := d.models
    let z := localChart o P τ s r a₀ G Q
    let I := d.bareAt N K extra
    let W := R.extra S t M o z F.columns I
    let y := reserveChart z W
    let c := orbitAllowance S t M D r y
    let v := shortAllowance S t M D
    let A := unitArch c v
    let fill := O.fillingCap
    let b := margins A K F.columns fill
    let f := rates A K F.columns
    let u₀ := grid a L r f b
    (Γ ⊢[PRAAx] w.orbitData S t D) → (Γ ⊢[PRAAx] fieldInput O₀.profile O₀.frame.cut r) →
    (Γ ⊢[PRAAx] le s₀.size o.base) → (Γ ⊢[PRAAx] le s₀.box (o.far*(x*o.base))) →
    (Γ ⊢[PRAAx] O.responseSides S t D u₀ K (O.diagramRate S t D y)) →
    (Γ ⊢[PRAAx] coefficientRank a L r) →
    (Γ ⊢[PRAAx] T₀.tests a₀ o r U H N) →
    (Γ ⊢[PRAAx] T.live a₀ N) →
    (Γ ⊢[PRAAx] auxiliaryTest G q₁ q₂ k a₀.degree N) →
    let clock := schedule S x t M p D r y
    (Γ ⊢[PRAAx] d.weightedClock S t M D F.columns z clock.mesh clock.horizon N) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x q₁ q₂ D r s₀ width Z₀ Q₀ O₀ O M τ s U H F L₀ tail p o K a L a₀ T G Q N Z u extra k d P R z I W y c v A fill b f u₀
    orbit field size box responses regular cols
    ratios aux clock comp
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have placeBound := (places_at S x t M p sources.andE₁ sources.andE₂ places).andE₂
  have bounds := TerminalRateLevel.bounds S x t seed sources.andE₁ sources.andE₂ places
  have hr := (w.selection_with_graph S t D left sources large div bounds orbit).andE₁.andE₂.andE₂
  have dims := O₀.paired_dimensions S t D C orbit hr field regular
  have hw : Γ ⊢[PRAAx] le one width := Common.one_le_mul _ _ (Common.one_le_succ _) dims.andE₁.andE₂
  have suffix := ColumnDictionary.assemble_suffix T₁ I₁ Z₀ w.profile.classes w.profile.columns r hw
  have sides := w.book_sides L₁ S t D u₀ C Q₀ _ right sources places orbit dims.andE₂.andE₂
    placeBound size box suffix responses
  exact scalar11_of_uniform_weighted S t seed O₀ T₀ C i left right sources large div
    dims.andE₁ dims.andE₂.andE₂ dims.andE₂.andE₁ hi conj Z u extra orbit field sides regular cols ratios aux comp

#print axioms scalar11_of_dictionary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
