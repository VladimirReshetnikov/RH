import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeHeight

/-! # Price the chain determinant from the individual lifts

The scalar occurs with exponent v. Each lift has its own array of
finite charges and its own cost at infinity. Compare their product
with the actual volume row only at primes below the chart extent. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedPrimeHeight (bound factors combine with_scalar)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalEmbeddingSource (fees)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)
open TerminalRateExactFees (Arch)

variable {Γ : List (Fm PTm 1)}

structure Costs where
  scalarArch : ZT 1
  scalarFinite : ZB
  liftArch : ZB
  liftFinite : ZB

def Costs.tests (c : Costs) (o : SourceData) (z : Chart) (a : Arch) (K E M L v : PTm 1) (h : ZT 1) :=
  let P := scale o z K E M L
  let T := fact o.far*E*fact L
  bound P c.scalarArch c.scalarFinite (ZT.ofNat (T*o.base)) ⋏
  factors P o.lifts c.liftArch c.liftFinite one (ZT.ofNat v*h) ⋏
  zle a.volume (c.liftArch.sum o.lifts (var 0)+ZT.ofNat v*c.scalarArch) ⋏
  TerminalDeterminantProduct.primeMajorant (volumeRow z)
    (combine (fees c.liftFinite one o.lifts) c.scalarFinite v) (z.extent o)

theorem Costs.height (c : Costs) (o : SourceData) (z : Chart) (a : Arch)
    (K E M L v : PTm 1) (h : ZT 1) (test : Γ ⊢[PRAAx] c.tests o z a K E M L v h) :
    let T := fact o.far*E*fact L
    Γ ⊢[PRAAx] bound (scale o z K E M L) a.volume (volumeRow z)
      (ZT.ofNat v*(ZT.ofNat (T*o.base)+ZT.ofNat o.lifts*h)) := by
  intro T
  dsimp only [tests] at test
  ipra_rcases test as ⟨scalar,lifts,arch,finite⟩
  have allCosts := with_scalar (M := M) (L := L) v rfl scalar lifts arch finite
  unfold bound at allCosts ⊢
  ipra_zle zsl allCosts

theorem volume_of_factors (s : Inputs) (x t B D M L v : PTm 1) (z : Chart) (a : Arch) (c : Costs)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hv : Γ ⊢[PRAAx] le one v)
    (degree : Γ ⊢[PRAAx] le one z.degree) (power : Γ ⊢[PRAAx] le one z.power) :
    let o := data s x t B (level s x t D)
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact L
    let ℓ := TerminalAmountReserve.level s x t B
    let Δ := amount s x t B D M L
    let β := budget K T o.lifts o.rank ℓ
    let h := lift T o.placeCount o.lifts o.base o.far (auxiliaryRank x) o.rank β Δ
    let b := TerminalRateExactFees.budget a z o K M L
    (Γ ⊢[PRAAx] c.tests o z a K E M L v h) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat T*b.volume+ZT.ofNat (K*v*o.lifts*o.rank*Δ))
      (ZT.ofNat (T*v*(ℓ+loss s x t B)))) := by
  intro o K E T ℓ Δ β h b tests
  exact volume_of_height s x t B D M L v z a right srcF srcG large hB hv degree power
    (c.height o z a K E M L v h tests)

#print axioms Costs.height
#print axioms volume_of_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
