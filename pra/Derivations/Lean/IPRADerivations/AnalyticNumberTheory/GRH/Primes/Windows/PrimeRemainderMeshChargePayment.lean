import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalRateGap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothChargeSchedule

/-! Choose the finite terminal and coarse gap payments for the center
and harmonic pole before the coarse mesh denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMeshChargePayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderRationalRateGap (nodeGapCost)
open PrimeRemainderZerothGridSchedule (horizonRatio)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Reserve the harmonic and center terminal budgets in the same
target used to choose the scan horizon. -/
def chargeTarget (A C D : PTm n) : PTm n := C*A*D+num 4*A*A*D

def inverseError (A j : PTm n) : PTm n := A*nodeGapCost A j

def chargeFloor (A D K : PTm n) : PTm n :=
  let B := inverseError A K
  B*D+((num 3*A+B)*A+A*B)*D

private theorem inverse_error_mono (A j K : PTm n) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] le (inverseError A j) (inverseError A K) := by
  ipra_le! with [hj, Common.mul_le_mul hj hj] using [inverseError, nodeGapCost]

/-- A single coarse floor pays inverse-rate replacement and the full
harmonic error at every vertex through order K. -/
theorem coarse_payments (A D K S j : PTm n)
    (hj : Γ ⊢[PRAAx] le j K) (hS : Γ ⊢[PRAAx] le (chargeFloor A D K) S) :
    let B := inverseError A j
    Γ ⊢[PRAAx] le (B*D) S ⋏ le (((num 3*A+B)*A+A*B)*D) S := by
  intro B
  have mono := inverse_error_mono A j K hj
  exact .andI (by ipra_le! with [mono, hS] using [chargeFloor, B])
    (by ipra_le! with [mono, hS] using [chargeFloor, B])

/-- The existing scan ratio pays both endpoint tails. The harmonic
payment allows the full scan length in its numerator. -/
theorem terminal_payments (A C D r target S N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (hTarget : Γ ⊢[PRAAx] le (chargeTarget A C D) target)
    (hN : Γ ⊢[PRAAx] le N (S*succ (horizonRatio A r target))) :
    let R := horizonRatio A r target
    Γ ⊢[PRAAx] le (C*A*D) (unit R) ⋏
      le ((A*(A*(succ S+N)))*D) (S*unit R) := by
  intro R
  let W := r+binaryLength (num 40*succ A)+binaryLength target
  have read : R = two*W := rfl
  have toUnit : Γ ⊢[PRAAx] le target (unit W) :=
    le_trans (binary_length_correct target).andE₁ (pw_le_pw_exp (by ipra_pos) (le_add_left _ _))
  have hWR : Γ ⊢[PRAAx] le (unit W) (unit R) := pw_le_pw_exp (by ipra_pos) (by
    rw [read]
    ipra_le! using [W])
  have center : Γ ⊢[PRAAx] le (C*A*D) (unit R) := by
    ipra_le! with [hTarget, toUnit, hWR] using [chargeTarget]
  have factor : Γ ⊢[PRAAx] le (num 4*A*A*D) (unit W) := by
    ipra_le! with [hTarget, toUnit] using [chargeTarget]
  have square := Common.mul_le_mul factor (RationalClosure.succ_le_two_pow W)
  have hRW : Γ ⊢[PRAAx] W+W ≐ R := by
    rw [read]
    ipra_ring
  have exponent : Γ ⊢[PRAAx] unit W*unit W ≐ unit R :=
    (pw_add two W W).eqSymm.eqTrans (congrAp2 powF hRW (.eqRefl two))
  have harmonic : Γ ⊢[PRAAx] le ((A*(A*(succ S+N)))*D) (S*unit R) := by
    change Γ ⊢[PRAAx] le N (S*succ R) at hN
    rw [read] at hN exponent ⊢
    ipra_le! with [hS, hN, square, exponent] using [W, unit]
  exact .andI center harmonic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMeshChargePayment
