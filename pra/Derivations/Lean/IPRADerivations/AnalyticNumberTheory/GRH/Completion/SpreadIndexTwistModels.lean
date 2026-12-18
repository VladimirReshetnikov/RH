import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexComputedTwists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeTwists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatPrices

/-! # One scalar comparison using the same twists at all stages

Use the selected basis, its measured graph, prime-dependent stacks and the cyclic model
for their relative norms. Both global corrections use a single unit
entry. The same two local ratios enter the product
formula, the volume comparison and the auxiliary height. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_refl)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Analysis.RationalValuationColumn (chargesAt)
open TerminalIndexNorm (Stacks gammaRatio volumeRatio)
open TerminalIndexStack (powerBasis)
open TerminalLatticeSample (fixed unitData unitArch withUnitEntry unit_estimates unit_live
  gammaIndex volumeIndex)
open SignedPrimeHeight (indexed atIndex)
open TerminalRateHeckeBudget (CyclicInputs LocalField PriceInputs FlatRows pairs localChart)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLatticeSample (fieldInput grid frameChecks)
open TerminalRateAccount (rates margins)
open TerminalRateHeckeBudget (reserveChart)
open TerminalRateClearing (denominator)
open TerminalRateLevel (normalize)
open TerminalLongFormBudget (rankFactor)
open TerminalRateHeckeBudget (projectedCost)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t seed : PTm 1)

theorem scalar11_of_twists (O : OrbitWitness) (c v : ZT 1)
    (T₀ : Stacks) (d : CyclicInputs) (E : LocalField) (q₁ q₂ : PTm 1)
    (I₀ : PriceInputs) (B : FlatRows) (Z : PTm 2) (u w : ZB)
    (fill J V u₀ i R₀ W₀ : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase S cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase S cutoffCoordinate t) (num 11)))
    (sizes : Γ ⊢[PRAAx] le one O.profile.rows ⋏ le one O.profile.classes) :
    let x := cutoffCoordinate
    let D := normalize S x seed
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
    let A := unitArch c v
    let a := unitData F L₀
    let L := withUnitEntry F L₀ tail
    let b := margins A K F.columns fill
    let a₀ := fixed a L r
    let T := T₀.build a₀
    let G := gammaRatio a₀ T.gamma
    let Q := volumeRatio a₀ T.volume
    let N := (localChart o one τ s r a₀ G Q).extent o
    let P := E.power N
    let R := (d.inputs E a₀ N).models N
    let z := localChart o P τ s r a₀ G Q
    let I₁ := I₀.withFlat B S t M D z q₁ q₂
    let I := I₁.reserved S t M D q₁ q₂
    let W := R.extra S t M o z F.columns I
    let y := reserveChart z W
    let f := rates A K F.columns
    (Γ ⊢[PRAAx] O.orbitData S t D) → (Γ ⊢[PRAAx] fieldInput a L r) →
    (Γ ⊢[PRAAx] le (grid a L r f b) u₀) →
    (Γ ⊢[PRAAx] O.twistSides S t D u₀ K fill R₀ W₀ c v) → (Γ ⊢[PRAAx] frameChecks a L r b J V u₀ i) →
    (Γ ⊢[PRAAx] T₀.tests a₀ o r U H N) →
    (Γ ⊢[PRAAx] projectedCost S t M D r y A) →
    (Γ ⊢[PRAAx] zle A.short (ZT.ofNat (rankFactor o.far o.base*TerminalAmountReserve.level S x t M))) →
    (Γ ⊢[PRAAx] le d.F.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le d.H.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] d.U.L.energies Z u w I.cost o.lifts d.U.u K (var 0)) →
    (Γ ⊢[PRAAx] d.U.L.tailTests o.lifts d.U.u N) →
    (Γ ⊢[PRAAx] d.tests E a₀ G Q q₁ q₂ o.lifts N I.rows) →
    (indexed Γ o.lifts ⊢[PRAAx] I₁.liftTests R S t M D r z F.columns q₁ q₂) →
    (indexed (indexed Γ o.lifts) (atIndex (quo o.rank two)) ⊢[PRAAx]
      I₀.flatSupportedPairs B R S t M D r z F.columns q₁ q₂) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x D M r τ s U H F L₀ tail p o K A a L b a₀ T G Q N P R z I₁ I W y f orbit field
    hu sides frame cols cov short
    countF countH energy tailTests tests lifts pairTests
  have hM : Γ ⊢[PRAAx] le one M := orbit.andE₁.andE₁
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hK : Γ ⊢[PRAAx] le one K :=
    (TerminalRateClearing.exact_scale S x t M sources.andE₁ sources.andE₂ places hM).andE₁
  have norm : Γ ⊢[PRAAx] zle A.volume (ZT.ofNat zero) ⋏ zle A.gamma (ZT.ofNat zero) :=
    .andI (zle_refl _) (zle_refl _)
  have bounds := TerminalRateLevel.bounds S x t seed sources.andE₁ sources.andE₂ places
  have selected := O.selection_with_graph S t D left sources large div bounds orbit
  have rank := selected.andE₁.andE₂.andE₂
  have support := O.support_positive S t D orbit rank.andE₁
  have shape := O.checks_of_twist_sides S t D u₀ K fill R₀ W₀ c v sizes.andE₁ rank.andE₂ sides
  have power : Γ ⊢[PRAAx] le one P := (d.inputs E a₀ N).power_positive N
  have degree := field.andE₁
  have high : Γ ⊢[PRAAx] le two o.lifts := le_trans (by ipra_le!) (lifts_large S x t places)
  have tests' := d.to_tests E a₀ G Q q₁ q₂ o.lifts N I.rows high degree tests
  have obs : Γ ⊢[PRAAx] R.measurementsAt S t M D r a₀ G Q P τ s q₁ q₂ I Z u w :=
    .andI countF (.andI countH (.andI energy (.andI tailTests
      ((d.inputs E a₀ N).comparisonsAt a₀ G Q q₁ q₂ o.lifts N I.rows tests'))))
  have price := I₁.prices_supported R S t M D r z F.columns q₁ q₂ left right sources large div hM
    degree bounds hq hp qwin pwin lifts (I₀.supportedPairs_of_flat B R S t M D r z F.columns q₁ q₂
      left right sources places hM hq hp pairTests)
  have paid := R.heights_at S t M D r a₀ G Q P τ s q₁ q₂ I Z u w A left right sources large div hM
    bounds (le_trans rank.andE₁ rank.andE₂) degree power hq hp qwin pwin norm obs price
  have orig : Γ ⊢[PRAAx] dvd (num 18480) S.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have params := selected_parameters S x t M D s sources.andE₁ sources.andE₂ large orig div hM bounds
  have guards := params.andE₂.andE₂.andE₂.andE₂
  unfold TerminalLatticeSample.charges at guards
  ipra_rcases guards as ⟨digits,width,far,len,pos⟩
  have cap := TerminalIndexEffective.bound o P τ s s digits width far len pos
  have ratios := d.ratios E a₀ T q₁ q₂ o.lifts N I.rows tests
  have localProof := T.places o P τ s r a₀ U H (powerBasis a.degree) degree rank.andE₂ cap
    selected.andE₂ ratios (T₀.tested a₀ o r U H N rfl degree cols)
  have live := unit_live F L₀ tail r degree
  have dims : Γ ⊢[PRAAx] TerminalLatticeSample.dimensions a r f :=
    .andI sizes.andE₁ (.andI sizes.andE₂ (.andI support
      (.andI rank.andE₂ (TerminalRateAccount.positive A K F.columns hK))))
  have upper := unit_estimates F L₀ tail r u₀ K fill c v degree hK shape
  exact scalar11_of_signed_heights S t M seed a L r P τ s (powerBasis a.degree)
    (chargesAt G P) (chargesAt Q P) A W b J V u₀ i (gammaIndex a L) (volumeIndex a L) left right sources large div hM
    power rank selected.andE₁.andE₁ selected.andE₁.andE₂.andE₁ field live dims hu upper frame localProof cov short paid

#print axioms scalar11_of_twists

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
