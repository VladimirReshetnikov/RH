import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeRatioGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSelected

/-! # The inverse height test from the five individual comparisons

Use a positive prefactor for each Gram ratio. Its reference and
norm factors are already nonzero by the two indexed comparisons.
The two remaining rows use the same pair of level primes. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under)
open LeanProofs.IPRA.Analysis.RationalProductValues (pairedOrder)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open SignedPrimeHeight (Evaluation Projection atIndex indexed multiplierPrice bound realAt combine row)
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

theorem scheduled_ratio_parts (s : Inputs) (x t B D r v : PTm 1) (z : Chart)
    (A : NormInput) (P : Projection 2) (a u w : PTm 2) (d g Q : PTm 1) (ζ : ZT 1)
    (h : ZT 1) (charges Y R : ZB)
    {q₁ q₂ : PTm 1} {A₁ A₂ : Evaluation} {M₁ M₂ e₁ e₂ : PTm 2}
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hq₂ : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s x t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s x t) (num 11))) :
    let p := level s x t D
    let o := data s x t B p
    let c := schedule s x t B p D r z
    let K := denominator s x t B
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let T := fact o.far*E*fact c.horizon
    let S := scale o z K E c.mesh c.horizon
    let n := quo o.rank two
    let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
    let U := E*allUnits o S.w o.far (var 0)
    let J := fact o.far*jets s x t B D c.mesh c.horizon
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ (atIndex n)
    (Δ ⊢[PRAAx] A₁.observations M₁ e₁ (reciprocal u) (atIndex q₁) (atIndex q₂)
      (atIndex n) S.index.N S.index.c) →
    (Δ ⊢[PRAAx] A₂.observations M₂ e₂ w (atIndex q₁) (atIndex q₂)
      (num 5*atIndex o.lifts) S.index.N S.index.c) →
    (Λ ⊢[PRAAx] A.checks S (length o.places) f o.base (offWeight x o.far o.base)
      (auxiliaryRank x) (pw x (num 34)) (fact o.far) c.mesh c.horizon
      (periodAt s x t D c.mesh c.horizon) E) →
    (Δ ⊢[PRAAx] under Q one (atIndex T) (ZT.ofNat (S.index.c*atIndex β))) →
    (Δ ⊢[PRAAx] P.tests (atIndex n) S.index.N Q) →
    (Λ ⊢[PRAAx] multiplierPrice S.index.index (multiply d g)
      (atIndex (atIndex c.mesh)) (atIndex (two*atIndex β)) ζ) →
    (Λ ⊢[PRAAx] Projection.pairedTests S.index.index P u (sndB (sndB (units o)))
      d g (atIndex (atIndex (fact o.far)))) →
    (Δ ⊢[PRAAx] bound S.index h charges (ZT.ofNat (atIndex v*(num 3*
      arch (atIndex T) (atIndex o.placeCount) (atIndex o.lifts) (atIndex o.base)+
      atIndex (auxiliaryRank x)*atIndex β)))) →
    (Δ ⊢[PRAAx] zle (realAt Y) h) →
    (Δ ⊢[PRAAx] primeMajorant (row R one)
      (combine charges (ratioFees A P (succ a) w (atIndex n) (atIndex o.lifts)) (atIndex v))
      S.index.N) →
    (Δ ⊢[PRAAx] (ratioParts A P u w h charges).tests S Y R T o.placeCount o.lifts o.base
      o.far (auxiliaryRank x) β n J U v) := by
  intro p o c K f E T S n β U J Δ Λ aux ram norm price image scalar pair cmp real finite
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have hp : Γ ⊢[PRAAx] le o.far p :=
    (TerminalRateSelected.selected s x t B D srcF srcG large orig div
      bounds.andE₁ bounds.andE₂).andE₂.andE₂.andE₂.andE₁
  have size := paired_small s x t q₁ q₂ srcF srcG places hq₁ hq₂ qwin pwin
  have tests := two_of_observations (m := o.lifts) (n := n) S hq₁ hq₂ aux ram
  have rows := scheduled_ratio_rows s x t B D r z A P u w d g (pairedOrder q₁ q₂ (num 4))
    Q ζ left right srcF srcG places hB hp size tests norm price image scalar pair
  have guard := Projection.ratio_guards (s := S.index) (m := atIndex n) (t := A.values)
    (q := A.multiplier) a norm.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ pair
  exact ratio_parts A P (succ a) u w h charges S Y R T o.placeCount o.lifts o.base
    o.far (auxiliaryRank x) β n J U v cmp rows real finite image guard

#print axioms scheduled_ratio_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
