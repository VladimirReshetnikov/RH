import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeIndexedDigits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDyadic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormInputs

/-! # A single schedule for the five inverse rows

First compute a reserve independent of the mesh. It pays for both
test-form multipliers and for all the clearing multipliers of the
main norms. The prime observations only see the signed charges,
so they can be checked before adding this reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Evaluation Family Projection Scale atIndex at_index indexed binaryPrice
  pairDigits digits_fit bound realAt combine row)
open TerminalDeterminantProduct (units)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirection (jets periodAt)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalDeterminantProduct (primeMajorant)

variable {Γ : List (Fm PTm 1)}

def readingsData (F : Family) (i : PTm 1) (A : NormInput) (P : Projection 2)
    (u w : PTm 2) (h : ZT 1) (charges Y R : ZB) : ProductData :=
  ⟨F,i,ratioParts A P u w h charges,Y,R⟩

def NormInput.reserve (A : NormInput) (m n H : PTm 1) := pairDigits m n (A.size H)

theorem measured_parts (s : Inputs) (x t B D r v : PTm 1) (z : Chart)
    (F G : Family) (i j : PTm 1) (A : NormInput) (P : Projection 2)
    (a u w : PTm 2) (d g Q H U₀ b k : PTm 1)
    (h : ZT 1) (charges Y R : ZB)
    {q₁ q₂ : PTm 1} {A₁ A₂ : Evaluation} {M₁ M₂ e₁ e₂ : PTm 2}
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (degree : Γ ⊢[PRAAx] le one z.degree)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hq₂ : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s x t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s x t) (num 11))) :
    let p := level s x t D
    let o := data s x t B p
    let n := quo o.rank two
    let Z := digits s x t B p
    let Z₀ := A.reserve o.lifts n H
    let data₀ := readingsData F i A P u w h charges Y R
    let data₁ := data₀.padRows (Z+Z₀)
    let y := jointChart z (data₁.table o v) G j
    let c := schedule s x t B p D r y
    let K := denominator s x t B
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let T := fact o.far*E*fact c.horizon
    let S := scale o z K E c.mesh c.horizon
    let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
    let U := E*allUnits o S.w o.far (var 0)
    let J := fact o.far*jets s x t B D c.mesh c.horizon
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ (atIndex n)
    (Δ ⊢[PRAAx] A₁.observations M₁ e₁ (reciprocal u) (atIndex q₁) (atIndex q₂)
      (atIndex n) S.index.N S.index.c) →
    (Δ ⊢[PRAAx] A₂.observations M₂ e₂ w (atIndex q₁) (atIndex q₂)
      (num 5*atIndex o.lifts) S.index.N S.index.c) →
    (Λ ⊢[PRAAx] A.readings S (length o.places) f o.base (offWeight x o.far o.base)
      (auxiliaryRank x) (pw x (num 34)) (fact o.far) c.mesh c.horizon
      (periodAt s x t D c.mesh c.horizon) E H U₀ b k) →
    (Δ ⊢[PRAAx] le one Q ⋏ le Q (pw two (S.index.c*atIndex Z))) →
    (Δ ⊢[PRAAx] P.tests (atIndex n) S.index.N Q) →
    (Λ ⊢[PRAAx] binaryPrice S.index.index (multiply d g) (atIndex (pred (two*atIndex Z)))) →
    (Λ ⊢[PRAAx] Projection.pairedTests S.index.index P u (sndB (sndB (units o)))
      d g (atIndex (atIndex (fact o.far)))) →
    (Δ ⊢[PRAAx] bound S.index h charges (ZT.ofNat (atIndex v*(num 3*
      arch (atIndex T) (atIndex o.placeCount) (atIndex o.lifts) (atIndex o.base)+
      atIndex (auxiliaryRank x)*atIndex β)))) →
    (Δ ⊢[PRAAx] zle (realAt Y) h) →
    (Δ ⊢[PRAAx] primeMajorant (row R one)
      (combine charges (ratioFees A P (succ a) w (atIndex n) (atIndex o.lifts)) (atIndex v))
      S.index.N) →
    (Δ ⊢[PRAAx] data₁.parts.tests S data₁.cost data₁.rows T o.placeCount o.lifts
      o.base o.far (auxiliaryRank x) β n J U v) := by
  intro p o n Z Z₀ data₀ data₁ y c K f E T S β U J Δ Λ aux ram norm price image scalar pair cmp real finite
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have hp : Γ ⊢[PRAAx] le o.far p :=
    (TerminalRateSelected.selected s x t B D srcF srcG large orig div
      bounds.andE₁ bounds.andE₂).andE₂.andE₂.andE₂.andE₁
  have cut := cofinal_cutoff_bounds s x t srcF srcG places
  have primeSize : Γ ⊢[PRAAx] le two p :=
    le_trans (le_base_pw (pw_one_le (le_trans (Common.one_le_succ _) cut.andE₁) two))
      (le_trans cut.andE₂.andE₂.andE₂.andE₁ hp)
  have hK := (TerminalRateClearing.exact_scale s x t B srcF srcG places hB).andE₁
  have room := padded_mesh s x t B p D r v (Z+Z₀) z data₀ G j hK degree primeSize
  have mesh := digits_fit (m := o.lifts) (n := n) (M := c.mesh) (A.size H)
    (show Γ ⊢[PRAAx] le Z₀ c.mesh from le_trans (by ipra_le!) room)
  have ht : Γ ⊢[PRAAx] le one (S.U*S.F) :=
    (norm_reserve s x t B p D r y left right srcF srcG places hB).andE₁
  have ti : Λ ⊢[PRAAx] le one (S.index.index.U*S.index.index.F) := by
    simpa only [Λ,Δ,Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul,one,PTm.subst_succ,
      PTm.subst_zero] using at_index (atIndex n) (at_index o.lifts ht)
  have checked := A.checks_of_readings S (length o.places) f o.base (offWeight x o.far o.base)
    (auxiliaryRank x) (pw x (num 34)) (fact o.far) c.mesh c.horizon (periodAt s x t D c.mesh c.horizon)
    E H U₀ b k ti mesh norm
  have pay := dyadic_prices s x t B p D r v z data₀ G j Q (multiply d g) Z₀
    left right srcF srcG places hB degree primeSize price scalar
  let ζ := ZT.ofNat (S.index.index.U*S.index.index.F*atIndex (pred (two*atIndex Z)))
  apply data₀.pad_parts (Z+Z₀)
  exact scheduled_ratio_parts s x t B D r v y (A.calibrated S f H U₀) P a u w d g Q ζ
    h charges Y R left right srcF srcG large div hB bounds hq₁ hq₂ qwin pwin
    aux ram checked pay.1 image pay.2 pair cmp real finite

#print axioms measured_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
