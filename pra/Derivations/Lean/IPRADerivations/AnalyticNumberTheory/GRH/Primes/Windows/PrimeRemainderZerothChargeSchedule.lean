import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothGridSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothCenterComparison

/-! Cofinal controls for the actual zeroth center and harmonic pole.
The center cap and cutoff are fixed before the grid denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 810000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothChargeSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono norm_from_distance_same)
open GaussianRationalL1 (baseBound initial_bounded)
open GaussianRationalMetric (bounded)
open GaussianSignedObservationReadback (realProjection)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderCenterObservation (withCenterObservation)
open PrimeRemainderObservationSchedule (scanHorizon)
open PrimeRemainderZerothCenterComparison (stored_center_distance)
open PrimeRemainderZerothCenteredReadback (centerSample)
open PrimeRemainderZerothGridSchedule (gridFloor horizonRatio)
open RationalSupMetric (denominatorOf numeratorOf)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def centerCap (z : PTm n) : PTm n := succ (RationalIntegerNormalization.positivePart (numeratorOf (baseBound (realProjection z))))

/-- The rounded center's norm is bounded before its factorial and the grid
denominator are chosen. -/
theorem stored_center_cap (data : Data) (z : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] bounded (centerSample (withCenterObservation data z) x) (centerCap (scalarAt z x)) one := by
  let Z := scalarAt z x
  let P := realProjection Z
  let D := denominatorOf (baseBound P)
  let C := RationalIntegerNormalization.positivePart (numeratorOf (baseBound P))
  let F := fact (scalarAt data.arithmetic.horizon x)
  have hD : Γ ⊢[PRAAx] le one D := RationalArgmin.denominator_positive _
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have center : Γ ⊢[PRAAx] bounded P C one :=
    bounded_radius_mono _ _ _ _ _ hD (le_refl one)
      (mul_le_mul_left C hD) (initial_bounded P)
  have round := distance_radius_mono _ _ _ _ one one hF (le_refl one)
    (mul_le_mul_left one hF) (stored_center_distance data z x)
  have near := norm_from_distance_same (le_refl one) round center
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by dsimp only [centerCap,P,Z,C]; ipra_ring)
    (.eqRefl _) near

theorem ratio_reaches_target (b r target : PTm n) :
    Γ ⊢[PRAAx] le (binaryLength target) (horizonRatio b r target) := by
  let W := r+binaryLength (num 40*succ b)+binaryLength target
  have h : Γ ⊢[PRAAx] le (binaryLength target) W := le_add_left _ _
  exact le_trans h (le_congr (one_mul W) (.eqRefl _) (mul_le_mul_right W (le_succ_self one)))

theorem center_tail_payment (b r target M : PTm n)
    (h : Γ ⊢[PRAAx] le (M*unit r) target) :
    Γ ⊢[PRAAx] le (M*unit r) (unit (horizonRatio b r target)) :=
  le_trans h (le_trans (binary_length_correct target).andE₁
    (pw_le_pw_exp (Common.one_le_succ one) (ratio_reaches_target b r target)))

/-- The endpoint correction in the linear mass is paid uniformly by the
same horizon ratio as the zeroth prime-mass tail. -/
theorem linear_tail_payment (b r target S H : PTm n)
    (hH : Γ ⊢[PRAAx] le H (S*succ (horizonRatio b r target))) :
    Γ ⊢[PRAAx] le (b*(H+S)*unit r) (S*unit (horizonRatio b r target)) := by
  let D := num 40*succ b
  let W := r+binaryLength D+binaryLength target
  let R := horizonRatio b r target
  have readR : R = two*W := rfl
  have gathered : Γ ⊢[PRAAx] le (H+S) (S*(R+two)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right S hH)
  have constant : Γ ⊢[PRAAx] le (b*(R+two)) (D*succ W) := by
    refine le_of_eq_add (d := (num 38*b+num 40)*succ W) ?_
    rw [readR]
    dsimp only [D]
    ipra_ring
  have left : Γ ⊢[PRAAx] le (D*unit r) (unit W) :=
    le_trans (binary_power_budget D r)
      (pw_le_pw_exp (Common.one_le_succ one) (le_add_right _ _))
  have right : Γ ⊢[PRAAx] le (succ W) (unit W) := RationalClosure.succ_le_two_pow W
  have raw := Common.mul_le_mul left right
  have price : Γ ⊢[PRAAx] le (b*(R+two)*unit r) (unit R) :=
    le_trans (mul_le_mul_right (unit r) constant)
      (le_congr (by ipra_ring) ((pw_add two W W).eqSymm.eqTrans
        (congrAp2 powF (by rw [readR]; ipra_ring) (.eqRefl two))) raw)
  exact le_trans (le_congr (.eqRefl _) (by ipra_ring)
    (mul_le_mul_right (unit r) (mul_le_mul_left b gathered))) (mul_le_mul_left S price)

theorem literal_scan_upper (grid : Grid) (ratio : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x)) :
    Γ ⊢[PRAAx] le (scalarAt (scanHorizon grid ratio) x) (scalarAt grid.denominator x*succ (scalarAt ratio x)) := by
  let S := scalarAt grid.denominator x
  let R := scalarAt ratio x
  have h : scalarAt (scanHorizon grid ratio) x = succ (S*R) := by
    simp only [scanHorizon,scalarAt,S,R,PTm.subst_succ,PTm.subst_mul]
  rw [h]
  exact le_of_eq_add (d := pred S)
    ((mul_succ _ _).eqTrans ((congrAdd (.eqRefl _) (Common.pos_of_one_le hS)).eqTrans (by ipra_ring)))

/-- One cofinal denominator can reserve independent original floors as
well as the linear pole and both signed entry payments. -/
def denominatorSchedule (b R r floor : PTm n) : PTm n :=
  succ (floor+gridFloor b R r+b*unit r)

theorem denominator_schedule (b R r floor : PTm n) :
    let S := denominatorSchedule b R r floor
    Γ ⊢[PRAAx] le one S ⋏ le floor S ⋏ le (gridFloor b R r) (succ S) ⋏ le (b*unit r) (succ S) := by
  intro S
  let A := gridFloor b R r
  let K := b*unit r
  have up : Γ ⊢[PRAAx] le ((floor+A)+K) S := le_succ_self _
  exact .andI (Common.one_le_succ _) (.andI (le_trans (le_add_right floor A)
    (le_trans (le_add_right _ K) up)) (.andI (le_trans (le_add_left A floor)
      (le_trans (le_add_right _ K) (le_trans up (le_succ_self S))))
    (le_trans (le_add_left K _) (le_trans up (le_succ_self S)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothChargeSchedule
