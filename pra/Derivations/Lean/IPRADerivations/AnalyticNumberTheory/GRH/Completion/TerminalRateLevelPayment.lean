import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateLevelSlack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateMeanPayment

/-! # Cost of the upper-level placement on the common mesh

The slack of the selected prime uses at most one twentieth of the
cubic level unit, before converting it to the quartic loss unit. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateLevelPayment

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchActualPrice (meshFloor horizonDemand)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateClassChange (levelSlack)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

private theorem pay (K f E a F G R ℓ : PTm 1)
    (slack : Γ ⊢[PRAAx] le R (f*E*a*(num 4*F+num 32*G)))
    (price : Γ ⊢[PRAAx] le (num 100*(K*f*a*(F+num 32*G))) (F*ℓ)) :
    Γ ⊢[PRAAx] le (num 20*(K*R)) (E*F*ℓ) := by
  ipra_le! with [mul_le_mul_left (num 20*K) slack,mul_le_mul_left E price]

theorem cofinal (s : Inputs) (x t B D M L : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L) :
    Γ ⊢[PRAAx] le (num 20*(denominator s x t B*levelSlack s x t B D M L))
      (levelPower (fullCount s.leftModulus x)*fact L*TerminalAmountReserve.level s x t B) := by
  let p := level s x t D
  let o := data s x t B p
  let f := fullCount s.leftModulus x
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  exact pay (denominator s x t B) f (levelPower f) (x*o.base) (fact L) (logNum M (fact L) o.base)
    (levelSlack s x t B D M L) (TerminalAmountReserve.level s x t B)
    (TerminalRateLevelSlack.cofinal s x t B D M L left sources large div hB bounds mesh horizon)
    (TerminalRateMeanPayment.linear_price s x t B p M (fact L) left right sources.andE₁ sources.andE₂ places hB)

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateLevelPayment
