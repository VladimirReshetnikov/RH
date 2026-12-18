import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexDictionaryTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTemplateTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeProductClock

/-! # The scalar comparison with an explicit finite product

Use the unit multiplier and zero additional reserve. At the
computed grid test the template and its reflection directly.
The logarithmic condition concerns the product of the retained
prime powers formed from the volume ratio and the order. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianColumnTransfer (ceiling)
open RationalGaussianEmbedding (scalarOne)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (placePeriod)
open TerminalLatticeSample (templateTests responses_of_templates unitBasisSize unitDictionary)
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

private theorem price_at_chart (M D r τ s v : PTm 1) (a : TerminalCorrectedGram.Data 1)
    (G Q : PTm 2) (q₁ q₂ k : PTm 1)
    (hk : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t M))
    (hd : Γ ⊢[PRAAx] le one a.degree)
    (hf : Γ ⊢[PRAAx] le one (fullCount S.leftModulus cutoffCoordinate)) :
    let x := cutoffCoordinate
    let p := level S x t D
    let o := data S x t M p
    let K := denominator S x t M
    let N := (localChart o one τ s r a G Q).extent o
    let d := AggregateInputs.uniform Q scalarOne zero q₁ q₂ k k v o.lifts a.degree N
    let z := localChart o d.P τ s r a G Q
    let W := d.models.extra S t M o z v (d.bareAt N K zero)
    let clock := schedule S x t M p D r (reserveChart z W)
    (Γ ⊢[PRAAx] AggregateInputs.productClock S t M D v z clock.mesh clock.horizon Q q₁ q₂ k) →
    (Γ ⊢[PRAAx] d.weightedClock S t M D v z clock.mesh clock.horizon N) := by
  intro x p o K N d z W clock test
  exact AggregateInputs.weighted_of_product S t M D r v z Q q₁ q₂ k k zero zero hk hd hf test

private theorem sampled (w : OrbitWitness) (L₁ T₁ I₁ Z₀ width D C u₀ K : PTm 1) (h : ZT 1) :
    let r := w.selectedRank S t D
    let Q₀ := ColumnDictionary.assemble T₁ I₁ Z₀ w.profile.classes w.profile.columns r width
    let O₀ := w.bookOrbit L₁ Q₀
    let O := O₀.pairedOrbit S t D C
    let a := O.profile
    let L₀ := O.frame.cut
    let L := withUnitEntry a L₀ (O.twistSegment S t D)
    let J := unitDictionary O₀.profile L₀ r (TerminalLatticeSample.Pairing.dictionary O₀.frame.cut)
    let W₀ := pairT (unitBasisSize O₀.profile L₀ r) zero
    (Γ ⊢[PRAAx] le one r ⋏ le r w.profile.columns) →
    (Γ ⊢[PRAAx] templateTests a.filling a.generator L T₁ W₀ J a.degree u₀
      a.classes a.rows a.coordinates a.group a.support (ceiling K h)) →
    (Γ ⊢[PRAAx] O.responseSides S t D u₀ K h) := by
  intro r Q₀ O₀ O a L₀ L J W₀ hr templates
  exact responses_of_templates I₁ Z₀ width hr.andE₁ hr.andE₂ templates

theorem scalar11_of_product (w : OrbitWitness) (L₁ T₁ I₁ : PTm 1)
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
    let k := pairs o.lifts (auxiliaryRank x)
    let d := AggregateInputs.uniform Q scalarOne zero q₁ q₂ k k F.columns o.lifts a₀.degree N
    let P := d.P
    let R := d.models
    let z := localChart o P τ s r a₀ G Q
    let I := d.bareAt N K zero
    let W := R.extra S t M o z F.columns I
    let y := reserveChart z W
    let c := orbitAllowance S t M D r y
    let v := shortAllowance S t M D
    let A := unitArch c v
    let fill := O.fillingCap
    let b := margins A K F.columns fill
    let f := rates A K F.columns
    let u₀ := grid a L r f b
    let J := unitDictionary O₀.profile L₀ r (TerminalLatticeSample.Pairing.dictionary O₀.frame.cut)
    let W₀ := pairT (unitBasisSize O₀.profile L₀ r) zero
    let a₁ := O.profile
    let L₂ := withUnitEntry a₁ L₀ tail
    let H₀ := ceiling K (O.diagramRate S t D y)
    (Γ ⊢[PRAAx] w.orbitData S t D) → (Γ ⊢[PRAAx] fieldInput O₀.profile O₀.frame.cut r) →
    (Γ ⊢[PRAAx] le s₀.size o.base) → (Γ ⊢[PRAAx] le s₀.box (o.far*(x*o.base))) →
    (Γ ⊢[PRAAx] templateTests a₁.filling a₁.generator L₂ T₁ W₀ J a₁.degree u₀
      a₁.classes a₁.rows a₁.coordinates a₁.group a₁.support H₀) →
    (Γ ⊢[PRAAx] coefficientRank a L r) →
    (Γ ⊢[PRAAx] T₀.tests a₀ o r U H N) →
    (Γ ⊢[PRAAx] T.live a₀ N) →
    (Γ ⊢[PRAAx] auxiliaryTest G q₁ q₂ k a₀.degree N) →
    let clock := schedule S x t M p D r y
    (Γ ⊢[PRAAx] AggregateInputs.productClock S t M D F.columns z clock.mesh clock.horizon Q q₁ q₂ k) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x q₁ q₂ D r s₀ width Z₀ Q₀ O₀ O M τ s U H F L₀ tail p o K a L a₀ T G Q N k d P R z I W y c v A fill b f u₀
    J W₀ a₁ L₂ H₀ orbit field size box templates regular cols
    ratios aux clock comp
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have bounds := TerminalRateLevel.bounds S x t seed sources.andE₁ sources.andE₂ places
  have hr := (w.selection_with_graph S t D left sources large div bounds orbit).andE₁.andE₂.andE₂
  have hK := (TerminalRateClearing.exact_scale S x t M sources.andE₁ sources.andE₂ places
    orbit.andE₁.andE₁).andE₁
  have hf : Γ ⊢[PRAAx] le one (fullCount S.leftModulus x) := by
    refine CenteredGeometricPrimeModelGuard.totient_positive (conductor _ _) ?_
    unfold conductor
    exact Common.one_le_mul _ _ sources.andE₁.andE₁ (by ipra_pos using [placePeriod])
  have pay := price_at_chart S t M D r τ s F.columns a₀ G Q q₁ q₂ k
    hK field.andE₁ hf comp
  have samples := sampled S t w L₁ T₁ I₁ Z₀ width D C u₀ K (O.diagramRate S t D y) hr templates
  exact scalar11_of_dictionary S t seed w L₁ T₁ I₁ T₀ C i left right sources large div hi conj
    scalarOne zero zero orbit field size box samples regular cols ratios aux pay

#print axioms scalar11_of_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
