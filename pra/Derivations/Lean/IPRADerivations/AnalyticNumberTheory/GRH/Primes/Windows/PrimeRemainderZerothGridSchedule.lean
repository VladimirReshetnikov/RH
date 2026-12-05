import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderObservationSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderObservedEntryFold

/-! Pay the literal zeroth exponential grid's finite prime-fold errors.
The horizon ratio and an upper cutoff are chosen before the grid denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothGridSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open PrimeRemainderDecaySchedule (negativeCost)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderObservationSchedule (geometric_scan_window scanHorizon)
open PrimeRemainderObservedEntryFold (active_cutoff_le_full)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def coefficientMass (b : PTm n) : PTm n := num 40*succ b

def horizonRatio (b r target : PTm n) : PTm n :=
  two*(r+binaryLength (coefficientMass b)+binaryLength target)

def cutoffExponent (b R : PTm n) : PTm n := num 4*(b*succ R)

def gridFloor (b R r : PTm n) : PTm n :=
  let B := cutoffExponent b R
  (unit B*(two*B))*b*unit r+unit r*negativeCost b zero

private theorem binary_length_at_most (a R : PTm n) (h : Γ ⊢[PRAAx] le a (unit R)) :
    Γ ⊢[PRAAx] le (binaryLength a) R := by
  refine .orE (lt_or_le R (binaryLength a)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal a R Prf.hyp0) h.wk)

/-- The binary length of the upper terminal cutoff grows linearly with the
horizon ratio. Doubling a paid exponent makes its geometric tail small
even after multiplication by the original harmonic coefficient mass. -/
theorem tail_payment (b r target N : PTm n)
    (hN : Γ ⊢[PRAAx] le N (unit (cutoffExponent b (horizonRatio b r target)))) :
    Γ ⊢[PRAAx] le ((num 4*(binaryLength N+num 4))*unit r) (unit (horizonRatio b r target)) := by
  let D := coefficientMass b
  let W := r+binaryLength D+binaryLength target
  let R := horizonRatio b r target
  let B := cutoffExponent b R
  have hB : Γ ⊢[PRAAx] le (binaryLength N) B := binary_length_at_most N B hN
  have coeff : Γ ⊢[PRAAx] le (num 4*(B+num 4)) (D*succ W) := by
    refine le_of_eq_add (d := num 8*b*W+num 24*b+num 40*W+num 24) ?_
    dsimp only [B,cutoffExponent,R,horizonRatio,D,coefficientMass,W]
    ipra_ring
  have left : Γ ⊢[PRAAx] le (D*unit r) (unit W) :=
    le_trans (binary_power_budget D r)
      (pw_le_pw_exp (Common.one_le_succ one) (le_add_right _ _))
  have right : Γ ⊢[PRAAx] le (succ W) (unit W) := RationalClosure.succ_le_two_pow W
  have raw := Common.mul_le_mul left right
  have join : Γ ⊢[PRAAx] unit W*unit W ≐ unit R :=
    (pw_add two W W).eqSymm.eqTrans (congrAp2 powF (by dsimp only [R,horizonRatio,W]; ipra_ring) (.eqRefl two))
  exact le_trans (mul_le_mul_right (unit r)
    (le_trans (mul_le_mul_left (num 4) (add_le_add_right (num 4) hB)) coeff))
    (le_congr (by ipra_ring) join raw)

/-- The two denominator-sensitive zeroth errors are paid by one bound
computed from the same upper terminal cutoff. -/
theorem denominator_payments (b R r S X : PTm n)
    (hX : Γ ⊢[PRAAx] le X (unit (cutoffExponent b R)))
    (hS : Γ ⊢[PRAAx] le (gridFloor b R r) (succ S)) :
    Γ ⊢[PRAAx] le ((X*(two*binaryLength X))*b*unit r) (succ S) ⋏
      le (unit r*negativeCost b zero) (succ S) := by
  let B := cutoffExponent b R
  let A := (unit B*(two*B))*b*unit r
  let N := unit r*negativeCost b zero
  have log := binary_length_at_most X B hX
  have norm := Common.mul_le_mul hX (mul_le_mul_left two log)
  exact .andI (le_trans (mul_le_mul_right (unit r) (mul_le_mul_right b norm))
    (le_trans (le_add_right A N) hS)) (le_trans (le_add_left N A) hS)

/-- The actual last active cut reaches the requested cutoff, and the
literal full cutoff fits the precomputed upper bound. -/
theorem literal_cutoffs (grid : Grid) (ratio : PTm 1) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (target : PTm n)
    (hTarget : Γ ⊢[PRAAx] le (binaryLength target) (scalarAt ratio x)) :
    let H := scanHorizon grid ratio
    let b := pw (scalarAt grid.scale x) (num 3)
    let R := scalarAt ratio x
    let X := scalarAt (lastCutoff grid (pred H)) x
    let N := scalarAt (lastCutoff grid H) x
    Γ ⊢[PRAAx] le target X ⋏ le X N ⋏ le N (unit (cutoffExponent b R)) ⋏
      le one (scalarAt H x) ⋏ le (scalarAt grid.denominator x*R) (scalarAt H x) := by
  intro H b R X N
  have read : scalarAt H x = succ (scalarAt grid.denominator x*R) := by
    simp only [H,scanHorizon,scalarAt,R,PTm.subst_succ,PTm.subst_mul]
  have oneH : Γ ⊢[PRAAx] le one (scalarAt H x) := by
    rw [read]
    exact Common.one_le_succ _
  have tail : Γ ⊢[PRAAx] le (scalarAt grid.denominator x*R) (scalarAt H x) := by
    rw [read]
    exact le_succ_self _
  have window := geometric_scan_window grid ratio x hS ha
  have active : Γ ⊢[PRAAx] le X N := active_cutoff_le_full grid H x hS oneH
  have req : Γ ⊢[PRAAx] le target X :=
    le_trans (binary_length_correct target).andE₁
      (le_trans (pw_le_pw_exp (Common.one_le_succ one) hTarget) window.andE₁)
  exact .andI req (.andI active (.andI window.andE₂ (.andI oneH tail)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothGridSchedule
