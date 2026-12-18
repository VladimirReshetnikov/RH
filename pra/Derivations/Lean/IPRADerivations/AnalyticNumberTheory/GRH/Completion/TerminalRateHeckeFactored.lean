import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainLogarithm
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePayment

/-! # The volume estimate from individual factors

Keep the real estimates, the denominator support tests and the finite
comparisons on the same scalar and lift factors. Only the prime-local
factorizations may vary with the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalChainVolume (under_multiplier)
open RationalLogarithmRate (under scalarFactors regular_of_scalarFactors)
open RationalPrimeValuation (integralTail integralFactors nonnegativeTail_product)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedPrimeHeight (Correction chainTests local_of_chains)
open TerminalGainWeight (size)
open TerminalJoinNearBound (loss)
open TerminalRateExactFees (Arch)
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedPrimeHeight (indexed)
open TerminalRateAccount (schedule)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount jets)

variable {Γ : List (Fm PTm 1)}

theorem volume_of_chains (s : Inputs) (x t B D r v : PTm 1) (z : Chart)
    (A : ProductData) (a : Arch) (X Y : SignedPrimeHeight.Chain) (d : Correction)
    (b₀ : ZT 1) (costs : ZB)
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
    let ζ := ZT.ofNat v*b₀+costs.sum o.lifts (var 0)
    (Γ ⊢[PRAAx] ramified V A.scalar A.count o.lifts (auxiliaryRank x) o.far T) →
    (indexed Γ o.lifts ⊢[PRAAx] A.parts.tests V A.cost A.rows T o.placeCount o.lifts o.base o.far
      (auxiliaryRank x) β n J P v) →
    (Γ ⊢[PRAAx] zle (a.volume+ζ) (A.arch o v)) →
    (Γ ⊢[PRAAx] under (zabs (numeratorOf d.base)) (denominatorOf d.base) K b₀) →
    (Γ ⊢[PRAAx] scalarFactors d.h costs o.lifts d.u K (var 0)) →
    (Γ ⊢[PRAAx] integralTail d.base (z.extent o)) →
    (Γ ⊢[PRAAx] integralFactors d.h o.lifts d.u (z.extent o)) →
    (Γ ⊢[PRAAx] chainTests X Y d (volumeRow z) A.rows (A.scalar.feeSum A.count)
      v o.lifts z.clearing (z.extent o)) →
    (Γ ⊢[PRAAx] le (two*size W (z.extent o) (var 0)) (z.clearing*c.mesh*v)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat T*b.volume+ZT.ofNat (K*v*o.lifts*k*Δ))
      (ZT.ofNat (T*v*(TerminalAmountReserve.level s x t B+loss s x t B)))) := by
  intro p o c K E T V k n β J P Δ b W ζ scalar lifted real base factors ht hf chains mass
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hd := (TerminalRateClearing.exact_scale s x t B srcF srcG high hB).andE₁
  have places := local_of_chains base.andE₁.andE₁ (regular_of_scalarFactors factors) chains
  exact volume_of_product s x t B D r v z A a (d.q v o.lifts) ζ left right srcF srcG
    large div hB bounds hv degree power scalar lifted real (under_multiplier v hd base factors)
    (nonnegativeTail_product v ht hf) places mass

#print axioms volume_of_chains

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
