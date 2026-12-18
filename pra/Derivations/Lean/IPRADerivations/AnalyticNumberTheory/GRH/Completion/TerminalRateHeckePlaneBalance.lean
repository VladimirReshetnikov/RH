import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePlanePrices
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeBalancedRows
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionPlaneFees

/-! # A single signed inequality for the two-prime comparison

Choose the archimedean comparison equal to the original cost and subtract
the realized plane contribution from the original charges. The chart
depends on the original rows, so this choice leaves the mesh unchanged.
The converse shows the inequality is necessary for any comparison with
the same plane, not just the computed one. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimePowerDyadic (mixed_pos)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (Projection atIndex indexed index_column combine prime_combine
  prime_refl prime_trans balancedBudget balancedCharges balanced_of_comparison of_balanced realAt row)
open TerminalDeterminantProduct (primeMajorant)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (I : PriceInputs) (A : FlatRows) (d : NormModels)
  (s : Inputs) (t B D r : PTm 1) (z : Chart) (v q₁ q₂ O J : PTm 1)

def planeColumns :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let Q := windowCharge s t B D z q₁ q₂ O J
  let T := windowReference s t B D z q₁ q₂
  let f := Projection.planeFees Q T (atIndex z.clearing) A.numerator A.denominator
    (atIndex (quo o.rank two)) (num 5*atIndex o.lifts)
  combine f f one

def withBalance : PriceInputs :=
  let f := planeColumns A s t B D z q₁ q₂ O J
  { I with
    compare := realAt I.cost
    charges := balancedCharges (row I.rows one) f (atIndex v) }

def balanceTest :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let P := I.withPlane s t B D z q₁ q₂ O J
  let F := P.withFlat A s t B D z q₁ q₂
  let R := F.reserved s t B D q₁ q₂
  let y := reserveChart z (d.extra s t B o z v R)
  let c := schedule s x t B p D r y
  let K := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact o.far*E*fact c.horizon
  let S := (scale o z K E c.mesh c.horizon).index
  let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
  let f := planeColumns A s t B D z q₁ q₂ O J
  balancedBudget S (realAt I.cost) (row I.rows one) f (atIndex v)
    (ZT.ofNat (atIndex v*(num 3*arch (atIndex T) (atIndex o.placeCount)
      (atIndex o.lifts) (atIndex o.base)+atIndex (auxiliaryRank x)*atIndex β)))

theorem plane_columns
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Δ := indexed Γ o.lifts
    let N := atIndex (z.extent o)
    let P := I.withPlane s t B D z q₁ q₂ O J
    let F := P.withFlat A s t B D z q₁ q₂
    let f := planeColumns A s t B D z q₁ q₂ O J
    let b := ratioFees F.norm F.projection (succ F.offset) F.ramValue
      (atIndex (quo o.rank two)) (atIndex o.lifts)
    Δ ⊢[PRAAx] primeMajorant f b N ⋏ primeMajorant b f N := by
  intro x o Δ N P F f b
  have pos : Δ ⊢[PRAAx] le one (windowCharge s t B D z q₁ q₂ O J) := mixed_pos _ _ _ _ _ _ _
  exact Projection.plane_columns (atIndex z.clearing) (atIndex (quo o.rank two))
    (num 5*atIndex o.lifts) N A.numerator A.denominator pos
    (window_reference_positive s t B D z q₁ q₂ hq hp)

theorem comparison_of_balance
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂) :
    let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
    let Δ := indexed Γ o.lifts
    let J₀ := I.withBalance A s t B D z v q₁ q₂ O J
    let P := J₀.withPlane s t B D z q₁ q₂ O J
    let F := P.withFlat A s t B D z q₁ q₂
    (Δ ⊢[PRAAx] I.balanceTest A d s t B D r z v q₁ q₂ O J) →
    (Δ ⊢[PRAAx] F.comparisonTests d s t B D r z v q₁ q₂) := by
  intro o Δ J₀ P F h
  have b := of_balanced h
  have e := (I.plane_columns A s t B D z q₁ q₂ O J hq hp).andE₁
  exact .andI b.andE₁ (.andI b.andE₂.andE₁
    (prime_trans b.andE₂.andE₂ (prime_combine (atIndex v) (prime_refl _ _) e)))

theorem balance_of_comparison
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂) :
    let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
    let Δ := indexed Γ o.lifts
    let P := I.withPlane s t B D z q₁ q₂ O J
    let F := P.withFlat A s t B D z q₁ q₂
    (Δ ⊢[PRAAx] F.comparisonTests d s t B D r z v q₁ q₂) →
    (Δ ⊢[PRAAx] I.balanceTest A d s t B D r z v q₁ q₂ O J) := by
  intro o Δ P F h
  have e := (I.plane_columns A s t B D z q₁ q₂ O J hq hp).andE₂
  have bound := prime_trans h.andE₂.andE₂ (prime_combine (atIndex v) (prime_refl _ _) e)
  have result := balanced_of_comparison (index_column _ _) h.andE₁ h.andE₂.andE₁ bound
  exact result

#print axioms plane_columns
#print axioms comparison_of_balance
#print axioms balance_of_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
