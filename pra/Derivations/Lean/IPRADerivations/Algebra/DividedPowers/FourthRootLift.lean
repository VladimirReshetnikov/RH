import IPRADerivations.Algebra.DividedPowers.ImaginaryLift
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence

/-! # Fourth roots across a nilpotent error

Solve U = 1/4 + X U² by finite iteration. Then Y = 2 X U
has the same nilpotence bound as X and (1 − Y)² = 1 − X.
A square-root correction using Y removes the error from γ⁴. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def squareGap (q F R S X j N : PTm n) :=
  let B := coeffScale q F j (coeffScale q F (num 8) (coeffUnit q F R S))
  coeffMul q F R S X (coeffScale q F two (quadraticIterate q F R S X B N))
omit [Coefficients] in
ipra_subst squareGap [subst_coeffMul,subst_coeffScale,subst_quadraticIterate,subst_coeffUnit]

def fourthRootLift (q F R S γ X j N : PTm n) :=
  imaginaryLift q F R S γ (squareGap q F R S X j N) j N
omit [Coefficients] in
ipra_subst fourthRootLift [subst_imaginaryLift,subst_squareGap]

variable [ModularCoefficients] (c : TableContext Γ)

theorem square_gap (X j N : PTm n)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F) :
    let Y := squareGap c.q c.F c.R c.S X j N
    (Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S Y N ≐ coeffZero c.q c.F) ∧
      (1 - constantTable c Y)^2 = 1 - constantTable c X := by
  intro Y
  let B := coeffScale c.q c.F j (coeffScale c.q c.F (num 8) (coeffUnit c.q c.F c.R c.S))
  let U := quadraticIterate c.q c.F c.R c.S X B N
  constructor
  · refine (coeff_power_product _ _ _ _ X (coeffScale c.q c.F two U) N c.hq c.hF c.hR).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ nil (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
  · have h : constantTable c U = constantTable c B + constantTable c X * constantTable c U ^ 2 :=
      quadratic_fixed_point c X B N nil
    have hj := table_scalar_inverse c _ _ inv
    rw [table_scalar_num] at hj
    norm_num at hj
    unfold B at h
    rw [constant_table_scale, constant_table_scale, table_scalar_num, constant_table_one] at h
    norm_num at h
    change (1 - constantTable c (coeffMul c.q c.F c.R c.S X (coeffScale c.q c.F two U))) ^ 2 = _
    rw [constant_table_mul, constant_table_two]
    linear_combination -4 * constantTable c X * h - constantTable c X * hj

theorem fourth_root_lift (a : Carrier c) (γ X j N : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F)
    (start : constantTable c γ ^ 4 = a * (1 - constantTable c X)) :
    constantTable c (fourthRootLift c.q c.F c.R c.S γ X j N) ^ 4 = a := by
  let Y := squareGap c.q c.F c.R c.S X j N
  let g := constantTable c (geometric c.q c.F c.R c.S Y N)
  obtain ⟨hy, eq⟩ := square_gap c X j N inv nil
  have hg : (1 - constantTable c Y) * g = 1 := constant_geometric c Y N hy
  have lifted := imaginary_lift_scaled c (-(constantTable c γ ^ 2 * g)) γ Y j N odd inv hy
    (by linear_combination -constantTable c γ ^ 2 * hg)
  unfold fourthRootLift
  rw [show 4 = 2 * 2 by decide, pow_mul, lifted, neg_neg, mul_pow, ← pow_mul,
    show 2 * 2 = 4 by decide, start,
    ← eq, _root_.mul_assoc, ← mul_pow, hg, one_pow, _root_.mul_one]

#print axioms subst_squareGap
#print axioms subst_fourthRootLift
#print axioms square_gap
#print axioms fourth_root_lift

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
