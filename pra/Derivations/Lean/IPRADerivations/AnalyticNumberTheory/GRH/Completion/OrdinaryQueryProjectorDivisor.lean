import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationPowerProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectionPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeClassLoss
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDefect

/-! # A projection denominator from the level primes and two class bounds

The exponent of the defect factor uses the quotient of the scale by
the rank. The class factor uses the entire scale. The allowed sizes
of the two class inputs imply the global estimate, independently of
the valuation comparisons still required at individual primes. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime level_primes)
open TerminalRateHeckeBudget (classBits classBound classInput classOrder class_input
  defectBits defectFactor defectInput defect_input digits image_bits)
open ValuationMul (scaled_power_product_bound)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def defect :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  let z := principalData q q.tailOrder (w.factors.precision q)
  defectInput (firstLevelPrime s x t) (secondLevelPrime s x t) z.base (auxiliaryRank x)

def classFactor (O J : PTm 1) :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  let R := auxiliaryRank x
  let f := fullCount s.leftModulus x
  classInput O (classOrder (firstLevelPrime s x t) (secondLevelPrime s x t) R f) J R f

def projector (j O J : PTm 1) :=
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  pw (w.defect q) (j*defectFactor z.placeCount z.lifts)*pw (classFactor q O J) (F.scale q).c

theorem projector_fits (j O J : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (scale : let z := principalData q q.tailOrder (w.factors.precision q)
      Γ ⊢[PRAAx] (w.factors.scale q).c ≐ j*z.rank)
    (odd : Γ ⊢[PRAAx] classBound O cutoffCoordinate)
    (classes : Γ ⊢[PRAAx] classBound J cutoffCoordinate) :
    Γ ⊢[PRAAx] w.projectorSize q (w.projector q j O J) := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  let B := w.factors.precision q
  let z := principalData q q.tailOrder B
  let p := fieldPrime s t
  let q₁ := firstLevelPrime s x t
  let q₂ := secondLevelPrime s x t
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high := guard.andE₂.andE₂
  have large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) high)
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ _
  have orders := level_primes s x t (query_modulus q) src high guard.andE₂.andE₁
  have h₁ := orders.andE₁.andE₁.andE₁
  have h₂ := orders.andE₁.andE₂.andE₁
  have win₁ := orders.andE₂.andE₁.andE₁.andE₂
  have win₂ := orders.andE₂.andE₁.andE₂.andE₂
  have A := defect_input s x t B p q₁ q₂ src.andE₁ src.andE₂ large hB h₁ h₂ win₁ win₂
  have H := class_input s x t q₁ q₂ O J src.andE₁ src.andE₂ large h₁ h₂ win₁ win₂ odd classes
  have room := (image_bits s x t B p (query_right_modulus q) src.andE₁ src.andE₂ large hB).andE₂
  refine scaled_power_product_bound (w.defect q) (classFactor q O J)
    (defectFactor z.placeCount z.lifts) z.rank j (w.factors.scale q).c
    (defectBits z.base) (classBits x) (digits s x t B p)
    A.andE₁ H.andE₁ A.andE₂ H.andE₂ scale ?_
  exact le_trans (add_le_add_left _ (mul_le_mul_left z.rank (le_add_right _ _))) room

#print axioms projector_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
