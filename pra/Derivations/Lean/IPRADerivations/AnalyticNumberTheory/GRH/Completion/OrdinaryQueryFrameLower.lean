import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramBlockLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrderBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySharedClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramLower

/-! # A lower bound on the chosen frame price

Retain the principal jet, the lifted jets and the exception prime
at the same mesh. One copy of the source logarithm leaves sixteen
units per place after paying the block rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open RationalGramLogBound (block_price_lower)
open TerminalDeterminantProduct (columnNumerator)
open TerminalGainArchActualPrice (rowDemand)
open TerminalGainArchScaledJet (jet)
open TerminalRateDirection (periodAt jets)
open TerminalRateDirectionBalance (branch diagram)
open TerminalRateProjectionAllowance (sourceAllowance)

variable {Γ : List (Fm PTm 1)}

private theorem frame_column (K E R Z f a A F O Y : PTm 1)
    (lower : Γ ⊢[PRAAx] le R Z) (logs : Γ ⊢[PRAAx] le (num 16*F) A) :
    Γ ⊢[PRAAx] zle
      (ZT.ofNat K*(ZT.ofNat (R+E*(num 16*f*a*F))-ZT.ofNat Y))
      (ZT.ofNat K*(ZT.ofNat (Z+E*(O+sourceAllowance f a A))-ZT.ofNat Y)) := by
  ipra_zle [sourceAllowance] 𝔞 K*sl lower + 𝔞 (K*E*O) + 𝔞 (K*E*f*a)*sl logs +
    𝔞 (num 19*K*E*f*a*A)

theorem frame_lower (q : Request) (M : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let z := sampleSource q M
    let P := samplePower q
    let w := orderPair q M
    let fee := w.factors.price q
    let B := fee.mesh
    let L := fee.horizon
    let K := (w.factors.scale q).K
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let x := cutoffCoordinate
    let I := fieldDiscriminant s
    let f := fullCount s.leftModulus x
    let c := totalPlaceCount x
    let E := levelPower f
    let F := fact L
    let a := x*z.base
    let H := jet B L E (periodAt s x t I B L) a
    let J := jets s x t (w.factors.precision q) I B L
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (P*K)*(ZT.ofNat (z.lifts*(c*H+z.rank*J)+E*(num 16*f*a*F))-
        ZT.ofNat (E*a*c*logNum B F z.exceptionPrime)))
      (ZT.ofNat (E*F)*(w.framePrice q-ZT.ofNat one)) := by
  intro z P w fee B L K s t x I f c E F a H J
  let T := w.factors.precision q
  let ℓ := z.exceptionPrime
  let Y := logNum B F ℓ
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have ht : Γ ⊢[PRAAx] le one T := Common.one_le_succ _
  have scales := w.gram_scales q guard
  have window := w.factors.price_window q guard
  have horizon := window.andE₂.andE₂.andE₂.andE₂
  have rows : Γ ⊢[PRAAx] le (B*rowDemand z.base) L :=
    le_trans (mul_le_mul_left B (le_trans (le_add_left _ _)
      (le_trans (le_add_right _ _) (le_add_right _ _)))) horizon
  have fit : Γ ⊢[PRAAx] le (B*pw z.base (num 25*z.lifts)) L :=
    le_trans (mul_le_mul_left B (le_trans (le_add_left _ _) (le_add_right _ _))) horizon
  have lower := TerminalRateDiagramLower.cofinal s x t T I B L src.andE₁ src.andE₂
    (modulus_six q) high ht window.andE₁ rows
  have bounds := TerminalGainArchBranchReserve.cofinal_bounds s x t T ℓ B L src.andE₁ src.andE₂
    high ht window.andE₁ fit
  have logs := bounds.andE₂.andE₂.andE₂.andE₁
  have four : Γ ⊢[PRAAx] le (num 4) (pw x two) :=
    le_congr (pw_numeral 2 2) (.eqRefl _) (pw_le_pw two bounds.andE₁)
  have three : Γ ⊢[PRAAx] le (num 3) (pw x (num 99)) :=
    le_trans (le_succ_self (num 3)) (le_trans four
      (pw_le_pw_exp (le_trans Common.one_le_two bounds.andE₁) (by ipra_le!)))
  have pad : Γ ⊢[PRAAx] le (num 3) (K*pw x (num 99)) :=
    le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul scales.andE₁ three)
  exact block_price_lower P (E*F) K (K*pw x (num 99)) (columnNumerator s t T I B L) _
    (TerminalRateProjectedColumn.auxiliary s t T) (Common.one_le_succ _) scales.andE₂ pad
    (frame_column K E (z.lifts*(c*H+z.rank*J)) (diagram s x t T I B L) f a
      (logNum B F z.base) F (branch x z.lifts f F Y) (E*a*c*Y) lower logs)

#print axioms frame_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
