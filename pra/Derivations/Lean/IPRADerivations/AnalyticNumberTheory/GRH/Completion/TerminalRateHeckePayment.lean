import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeTail

/-! # Pay for the chain on the scheduled chart

The signed cost of the rational multiplier and its valuation table
are handled once, after all lifts. Only the computed comparison table
needs a separate size bound. Its signs need not agree. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalLogarithmRate (under)
open RationalPrimeValuation (nonnegativeTail)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalDeterminantProduct (localBounds)
open TerminalGainWeight (size)
open TerminalJoinNearBound (loss)
open TerminalRateExactFees (Arch)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open SignedPrimeHeight (Family bound indexed family combine product)
open TerminalEmbeddingSource (fees)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateAccount (demand schedule)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalDeterminantProduct (primeMajorant)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount jets)

variable {Γ : List (Fm PTm 1)}

theorem volume_of_weighted (s : Inputs) (x t B D r v : PTm 1) (z : Chart)
    (A : ProductData) (a : Arch) (q : PTm 1) (ζ : ZT 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (hv : Γ ⊢[PRAAx] le one v) (degree : Γ ⊢[PRAAx] le one z.degree)
    (power : Γ ⊢[PRAAx] le one z.power) :
    let p := level s x t D
    let o := data s x t B p
    let c := schedule s x t B p D r z
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact c.horizon
    let V := scale o z K E c.mesh c.horizon
    let k := o.rank
    let Δ := amount s x t B D c.mesh c.horizon
    let b := TerminalRateExactFees.budget a z o K c.mesh c.horizon
    let W := A.table o v
    (Γ ⊢[PRAAx] ramified V A.scalar A.count o.lifts (auxiliaryRank x) o.far T) →
    (Γ ⊢[PRAAx] A.weighted s x t B D r v z) →
    (Γ ⊢[PRAAx] zle (a.volume+ζ) (A.arch o v)) →
    (Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) K ζ) →
    (Γ ⊢[PRAAx] nonnegativeTail q (z.extent o)) →
    (Γ ⊢[PRAAx] localBounds (volumeRow z) W q z.clearing (z.extent o) (var 0)) →
    (Γ ⊢[PRAAx] le (two*size W (z.extent o) (var 0)) (z.clearing*c.mesh*v)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat T*b.volume+ZT.ofNat (K*v*o.lifts*k*Δ))
      (ZT.ofNat (T*v*(TerminalAmountReserve.level s x t B+loss s x t B)))) := by
  intro p o c K E T V k Δ b W scalar lifted real arch tail places mass
  have hd := (TerminalRateClearing.exact_scale s x t B srcF srcG high hB).andE₁
  have hc : Γ ⊢[PRAAx] le one z.clearing := Common.one_le_mul _ _ degree power
  let β := budget K T o.lifts k (TerminalAmountReserve.level s x t B)
  let h := lift T o.placeCount o.lifts o.base o.far (auxiliaryRank x) k β Δ
  have first := (scalar_prices (scalar_size s x t B p srcF srcG high hB) scalar).andE₁
  have cost := accumulate_weighted (A := A) (o := o) (V := V) (h := h) (v := v)
    first lifted real
  have paid := scheduled_allowance s x t B p D r z E v (W := W) hd hc hv mass
  have combined := scheduled_tail s x t B p D r z E v hd arch tail places paid cost
  apply volume_of_height s x t B D c.mesh c.horizon v z a right srcF srcG high hB hv degree power
  exact SignedPrimeHeight.mono combined (le_refl _) (le_refl _) (by
    unfold target
    ipra_zle 0)

theorem volume_of_product (s : Inputs) (x t B D r v : PTm 1) (z : Chart)
    (A : ProductData) (a : Arch) (q : PTm 1) (ζ : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (hv : Γ ⊢[PRAAx] le one v) (degree : Γ ⊢[PRAAx] le one z.degree)
    (power : Γ ⊢[PRAAx] le one z.power) :
    let p := level s x t D
    let o := data s x t B p
    let c := schedule s x t B p D r z
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact c.horizon
    let V := scale o z K E c.mesh c.horizon
    let k := o.rank
    let n := quo k two
    let β := budget K T o.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact o.far*jets s x t B D c.mesh c.horizon
    let P := E*allUnits o (column c.mesh c.horizon) o.far (var 0)
    let Δ := amount s x t B D c.mesh c.horizon
    let b := TerminalRateExactFees.budget a z o K c.mesh c.horizon
    let W := A.table o v
    (Γ ⊢[PRAAx] ramified V A.scalar A.count o.lifts (auxiliaryRank x) o.far T) →
    (indexed Γ o.lifts ⊢[PRAAx] A.parts.tests V A.cost A.rows T o.placeCount o.lifts o.base o.far
      (auxiliaryRank x) β n J P v) →
    (Γ ⊢[PRAAx] zle (a.volume+ζ) (A.arch o v)) →
    (Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) K ζ) →
    (Γ ⊢[PRAAx] nonnegativeTail q (z.extent o)) →
    (Γ ⊢[PRAAx] localBounds (volumeRow z) W q z.clearing (z.extent o) (var 0)) →
    (Γ ⊢[PRAAx] le (two*size W (z.extent o) (var 0)) (z.clearing*c.mesh*v)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat T*b.volume+ZT.ofNat (K*v*o.lifts*k*Δ))
      (ZT.ofNat (T*v*(TerminalAmountReserve.level s x t B+loss s x t B)))) := by
  intro p o c K E T V k n β J P Δ b W scalar lifted real arch tail places mass
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have rows := weighted_of_parts s x t B D r v z A left right srcF srcG large div hB bounds lifted
  exact volume_of_weighted s x t B D r v z A a q ζ right srcF srcG high hB hv degree power
    scalar rows real arch tail places mass

#print axioms volume_of_weighted
#print axioms volume_of_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
