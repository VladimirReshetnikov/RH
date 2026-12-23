import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeInverse

/-! # Apply the common direction identity under the lift binder

Each comparison uses the same harmonic mesh and the same prime
support. At least one unit of height per target dimension remains
available after pricing all factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedPrimeHeight (factors indexed)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchActualPrice (meshFloor horizonDemand)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount jets)

variable {Γ : List (Fm PTm 1)}

theorem scheduled_lifts_at (s : Inputs) (x t B D M L : PTm 1)
    (V : SignedPrimeHeight.Scale) (hw : V.w = column M L)
    (A : Parts) (v : PTm 1) (a : ZB) (R : ZB)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L) :
    let p := level s x t D
    let o := data s x t B p
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact L
    let k := o.rank
    let n := quo k two
    let β := budget (denominator s x t B) T o.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact o.far*jets s x t B D M L
    let P := E*allUnits o (column M L) o.far (var 0)
    let Δ := amount s x t B D M L
    let η := inverseSlack k β o.far T
    let h := lift T o.placeCount o.lifts o.base o.far (auxiliaryRank x) k β Δ
    (indexed Γ o.lifts ⊢[PRAAx] A.tests V a R T o.placeCount o.lifts o.base o.far
        (auxiliaryRank x) β n J P v) →
    (Γ ⊢[PRAAx] le T (o.lifts*η) ⋏ factors V o.lifts a R one (ZT.ofNat v*(h-ZT.ofNat η))) := by
  intro p o E T k n β J P Δ η h test
  ipra_rcases scheduled_terms s x t B D M L left right srcF srcG large div hB bounds mesh horizon as
    ⟨even,gap,room,minimum,saved⟩
  have hm : Γ ⊢[PRAAx] le one o.lifts := pw_one_le Common.one_le_two _
  have cost : Γ ⊢[PRAAx] le T (o.lifts*η) := by
    exact le_trans minimum (le_trans saved
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right η hm)))
  exact .andI cost (all_lifts (s := V) (M := M) (L := L) hw A a R
    T o.placeCount o.lifts o.base o.far (auxiliaryRank x) k β n J P Δ v η even gap room test)

theorem scheduled_lifts (s : Inputs) (x t B D M L : PTm 1) (z : Chart)
    (A : Parts) (v : PTm 1) (a : ZB) (R : ZB)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L) :
    let p := level s x t D
    let o := data s x t B p
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact L
    let V := scale o z K E M L
    let k := o.rank
    let n := quo k two
    let β := budget K T o.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact o.far*jets s x t B D M L
    let P := E*allUnits o (column M L) o.far (var 0)
    let Δ := amount s x t B D M L
    let η := inverseSlack k β o.far T
    let h := lift T o.placeCount o.lifts o.base o.far (auxiliaryRank x) k β Δ
    (indexed Γ o.lifts ⊢[PRAAx] A.tests V a R T o.placeCount o.lifts o.base o.far
        (auxiliaryRank x) β n J P v) →
    (Γ ⊢[PRAAx] le T (o.lifts*η) ⋏ factors V o.lifts a R one (ZT.ofNat v*(h-ZT.ofNat η))) := by
  intro p o K E T V k n β J P Δ η h test
  exact scheduled_lifts_at s x t B D M L V rfl A v a R left right srcF srcG large div hB
    bounds mesh horizon test

#print axioms scheduled_lifts_at
#print axioms scheduled_lifts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
