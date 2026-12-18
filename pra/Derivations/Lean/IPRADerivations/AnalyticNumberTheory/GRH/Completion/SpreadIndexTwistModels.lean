import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexComputedTwists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeTwists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatPrices

/-! # One scalar comparison using the same twists at all stages

Use one selected graph, prime-dependent stacks and the cyclic model
for their relative norms. The same two ratios enter the product
formula, the volume comparison and the auxiliary height. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Analysis.RationalGraphColumns (divisor)
open LeanProofs.IPRA.Analysis.RationalValuationColumn (chargesAt)
open TerminalIndexNorm (Stacks gammaRatio volumeRatio)
open TerminalIndexStack (powerBasis)
open TerminalIndexSplit (graphPrice)
open TerminalLatticeSample (fixed)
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
open TerminalJoinNearBound (rankFraction translateCount)
open TerminalLatticeSample (Margins fieldInput liveEntries dimensions grid estimates frameChecks)
open TerminalRateAccount (rates)
open TerminalRateHeckeBudget (reserveChart)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)
open TerminalTraceGram (Data)
open TerminalRateLevel (normalize)
open TerminalLongFormBudget (rankFactor)
open TerminalRateHeckeBudget (projectedCost)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t M seed : PTm 1)

theorem scalar11_of_twists (a : Data 1) (L r τ s : PTm 1) (A : Arch)
    (T₀ : Stacks) (U H : PTm 1) (d : CyclicInputs) (E : LocalField) (q₁ q₂ : PTm 1)
    (I₀ : PriceInputs) (B : FlatRows) (Z : PTm 2) (u w : ZB)
    (b : Margins) (J V u₀ i j l : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase S cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase S cutoffCoordinate t) (num 11)))
    (norm : Γ ⊢[PRAAx] zle A.volume (ZT.ofNat zero) ⋏ zle A.gamma (ZT.ofNat zero))
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r a.columns)
    (frac : Γ ⊢[PRAAx] rankFraction S cutoffCoordinate t r a.columns)
    (count : Γ ⊢[PRAAx] translateCount S cutoffCoordinate t M τ s a.columns) :
    let x := cutoffCoordinate
    let D := normalize S x seed
    let p := level S x t D
    let o := data S x t M p
    let K := denominator S x t M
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
    let W := R.extra S t M o z a.columns I
    let y := reserveChart z W
    let f := rates A K a.columns
    (Γ ⊢[PRAAx] fieldInput a L r) → (Γ ⊢[PRAAx] liveEntries a L r j l) →
    (Γ ⊢[PRAAx] dimensions a r f) → (Γ ⊢[PRAAx] le (grid a L r f b) u₀) →
    (Γ ⊢[PRAAx] estimates a L r f b u₀) → (Γ ⊢[PRAAx] frameChecks a L r b J V u₀ i) →
    (Γ ⊢[PRAAx] graphPrice o τ s (divisor U H r) (var 0)) →
    (Γ ⊢[PRAAx] T₀.tests a₀ o r U H N) →
    (Γ ⊢[PRAAx] projectedCost S t M D r y A) →
    (Γ ⊢[PRAAx] zle A.short (ZT.ofNat (rankFactor o.far o.base*TerminalAmountReserve.level S x t M))) →
    (Γ ⊢[PRAAx] le d.F.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le d.H.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] d.U.L.energies Z u w I.cost o.lifts d.U.u K (var 0)) →
    (Γ ⊢[PRAAx] d.U.L.tailTests o.lifts d.U.u N) →
    (Γ ⊢[PRAAx] d.tests E a₀ G Q q₁ q₂ o.lifts N I.rows) →
    (indexed Γ o.lifts ⊢[PRAAx] I₁.liftTests R S t M D r z a.columns q₁ q₂) →
    (indexed (indexed Γ o.lifts) (atIndex (quo o.rank two)) ⊢[PRAAx]
      I₀.flatSupportedPairs B R S t M D r z a.columns q₁ q₂) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x D p o K a₀ T G Q N P R z I₁ I W y f field live dims hu upper frame graph cols cov short
    countF countH energy tail tests lifts pairTests
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have bounds := TerminalRateLevel.bounds S x t seed sources.andE₁ sources.andE₂ places
  have power : Γ ⊢[PRAAx] le one P := (d.inputs E a₀ N).power_positive N
  have degree := field.andE₁
  have high : Γ ⊢[PRAAx] le two o.lifts := le_trans (by ipra_le!) (lifts_large S x t places)
  have tests' := d.to_tests E a₀ G Q q₁ q₂ o.lifts N I.rows high degree tests
  have obs : Γ ⊢[PRAAx] R.measurementsAt S t M D r a₀ G Q P τ s q₁ q₂ I Z u w :=
    .andI countF (.andI countH (.andI energy (.andI tail
      ((d.inputs E a₀ N).comparisonsAt a₀ G Q q₁ q₂ o.lifts N I.rows tests'))))
  have price := I₁.prices_supported R S t M D r z a.columns q₁ q₂ left right sources large div hM
    degree bounds hq hp qwin pwin lifts (I₀.supportedPairs_of_flat B R S t M D r z a.columns q₁ q₂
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
    graph ratios (T₀.tested a₀ o r U H N degree cols)
  exact scalar11_of_signed_heights S t M seed a L r P τ s (powerBasis a.degree)
    (chargesAt G P) (chargesAt Q P) A W b J V u₀ i j l left right sources large div hM
    power rank frac count field live dims hu upper frame localProof cov short paid

#print axioms scalar11_of_twists

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
