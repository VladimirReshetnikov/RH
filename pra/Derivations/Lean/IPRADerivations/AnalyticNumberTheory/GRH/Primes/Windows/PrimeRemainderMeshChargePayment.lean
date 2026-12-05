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
  have square := Common.mul_le_mul hj (mul_le_mul_right (two*A) hj)
  unfold inverseError nodeGapCost
  exact mul_le_mul_left A (add_le_add₂ (mul_le_mul_right _ square) (mul_le_mul_right _ hj))

/-- A single coarse floor pays inverse-rate replacement and the full
harmonic error at every vertex through order K. -/
theorem coarse_payments (A D K S j : PTm n)
    (hj : Γ ⊢[PRAAx] le j K) (hS : Γ ⊢[PRAAx] le (chargeFloor A D K) S) :
    let B := inverseError A j
    Γ ⊢[PRAAx] le (B*D) S ⋏ le (((num 3*A+B)*A+A*B)*D) S := by
  intro B
  have mono := inverse_error_mono A j K hj
  have harmonic := add_le_add₂ (mul_le_mul_right A (add_le_add_left (num 3*A) mono))
    (mul_le_mul_left A mono)
  exact .andI
    (le_trans (mul_le_mul_right D mono) (le_trans (le_add_right _ _) hS))
    (le_trans (mul_le_mul_right D harmonic) (le_trans (le_add_left _ _) hS))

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
  have hW : Γ ⊢[PRAAx] le (binaryLength target) W := le_add_left _ _
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have toUnit := le_trans (binary_length_correct target).andE₁ (pw_le_pw_exp h2 hW)
  have hWR : Γ ⊢[PRAAx] le W R :=
    le_congr (one_mul W) (.eqRefl _) (mul_le_mul_right W h2)
  have center : Γ ⊢[PRAAx] le (C*A*D) (unit R) :=
    le_trans (le_trans (le_add_right (C*A*D) _) hTarget)
      (le_trans toUnit (pw_le_pw_exp h2 hWR))
  have twoS : Γ ⊢[PRAAx] le (succ S) (S*two) :=
    le_congr (succ_eq_add_one S).eqSymm (by ipra_ring) (add_le_add_left S hS)
  have span : Γ ⊢[PRAAx] le (succ S+N) (S*(R+num 3)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ twoS hN)
  have linear : Γ ⊢[PRAAx] le (R+num 3) (num 4*succ W) := by
    rw [read]
    exact le_of_eq_add (d := two*W+one) (by ipra_ring)
  have factor : Γ ⊢[PRAAx] le (num 4*A*A*D) (unit W) :=
    le_trans (le_trans (le_add_left (num 4*A*A*D) _) hTarget) toUnit
  have square := Common.mul_le_mul factor (RationalClosure.succ_le_two_pow W)
  have exponent : Γ ⊢[PRAAx] unit W*unit W ≐ unit R :=
    (pw_add two W W).eqSymm.eqTrans (congrAp2 powF (by rw [read]; ipra_ring) (.eqRefl two))
  have price : Γ ⊢[PRAAx] le (A*A*D*(R+num 3)) (unit R) :=
    le_trans (mul_le_mul_left (A*A*D) linear) (le_congr (by ipra_ring) exponent square)
  have harmonic : Γ ⊢[PRAAx] le ((A*(A*(succ S+N)))*D) (S*unit R) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_right D (mul_le_mul_left A (mul_le_mul_left A span)))) (mul_le_mul_left S price)
  exact .andI center harmonic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMeshChargePayment
