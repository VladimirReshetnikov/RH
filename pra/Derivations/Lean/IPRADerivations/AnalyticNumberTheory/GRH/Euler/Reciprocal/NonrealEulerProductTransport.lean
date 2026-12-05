import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerCenterPayment
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Combine the three finite Euler inverse estimates at a shared clock. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerProductTransport

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (qone power bound_congr bounded_product_one)
open GaussianRationalPowerAlgebra (power_product qmul_shuffle unit_bounded norm_one)
open GaussianRationalSyntheticDivision (qmul_congr qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalPowerDifference (budget power_distance_bound bounded_power_integer)
open GaussianRationalRoundedPower (qone_power)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono norm_from_distance_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (product_distance)
open NonrealEulerCenterPayment (eulerCombination)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Finite multiplicative rearrangement at the authentic powers 3, 4, 1. -/
theorem combination_product (p q r u v w : PTm n) :
    Γ ⊢[PRAAx] qmul (eulerCombination p q r) (eulerCombination u v w) ≐
      eulerCombination (qmul p u) (qmul q v) (qmul r w) :=
  (qmul_shuffle (power p (num 3)) (qmul (power q (num 4)) r)
    (power u (num 3)) (qmul (power v (num 4)) w)).eqTrans
    (qmul_congr (power_product p u (num 3)).eqSymm
      ((qmul_shuffle (power q (num 4)) r (power v (num 4)) w).eqTrans
        (qmul_congr (power_product q v (num 4)).eqSymm (.eqRefl _))))

private theorem near_one_bound (q D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded q qone one D) : Γ ⊢[PRAAx] bounded q two one := by
  have cap := unit_bounded (Γ := Γ) qone norm_one
  have near := distance_radius_mono q qone one D one one hD (le_refl one)
    (le_congr (one_mul one).eqSymm (one_mul D).eqSymm hD) h
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (norm_from_distance_same (le_refl one) near cap)

private theorem power3_budget : Γ ⊢[PRAAx] budget (two : PTm n) one (num 3) ≐ num 12 := by
  have base : Γ ⊢[PRAAx] pw two (pred (num 3)) ≐ num 4 :=
    (congrAp2 powF (pred_succ (num 2)) (.eqRefl two)).eqTrans (pw_numeral 2 2)
  exact (congrMul (congrMul (.eqRefl _) base) (.eqRefl _)).eqTrans (by ipra_ring)

private theorem power4_budget : Γ ⊢[PRAAx] budget (two : PTm n) one (num 4) ≐ num 32 := by
  have base : Γ ⊢[PRAAx] pw two (pred (num 4)) ≐ num 8 :=
    (congrAp2 powF (pred_succ (num 3)) (.eqRefl two)).eqTrans (pw_numeral 2 3)
  exact (congrMul (congrMul (.eqRefl _) base) (.eqRefl _)).eqTrans (by ipra_ring)

/-- An error of 1/2048 in each inverse estimate pays the final quarter
error after the 3, 4, 1 powers and product. -/
theorem product_near_one (p q r u v w : PTm n)
    (hp : Γ ⊢[PRAAx] distanceBounded (qmul p u) qone one (num 2048))
    (hq : Γ ⊢[PRAAx] distanceBounded (qmul q v) qone one (num 2048))
    (hr : Γ ⊢[PRAAx] distanceBounded (qmul r w) qone one (num 2048)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (eulerCombination p q r) (eulerCombination u v w)) qone one (num 4) := by
  let D : PTm n := num 2048
  let X := qmul p u
  let Y := qmul q v
  let Z := qmul r w
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 2047)
  have h4 : Γ ⊢[PRAAx] le one (num 4 : PTm n) := Common.one_le_succ (num 3)
  have cap := unit_bounded (Γ := Γ) qone norm_one
  have capTwo : Γ ⊢[PRAAx] bounded (qone : PTm n) two one :=
    GaussianCoefficientNameBounds.bounded_radius_mono_one (le_succ_self one) cap
  have bx := near_one_bound X D hD hp
  have by' := near_one_bound Y D hD hq
  have bz := near_one_bound Z D hD hr
  have dx : Γ ⊢[PRAAx] distanceBounded (power X (num 3)) qone (num 12) D :=
    distance_congr (.eqRefl _) (qone_power _) power3_budget (.eqRefl _)
      (power_distance_bound X qone two one D (num 3) hD bx capTwo hp)
  have dy : Γ ⊢[PRAAx] distanceBounded (power Y (num 4)) qone (num 32) D :=
    distance_congr (.eqRefl _) (qone_power _) power4_budget (.eqRefl _)
      (power_distance_bound Y qone two one D (num 4) hD by' capTwo hq)
  have prodCap : Γ ⊢[PRAAx] bounded (qmul (power Y (num 4)) Z) (num 32) one :=
    bound_congr (.eqRefl _) ((congrMul (pw_numeral 2 4) (.eqRefl two)).eqTrans (by ipra_ring)) (.eqRefl _)
      (bounded_product_one (bounded_power_integer Y two (num 4) by') bz)
  have prodNear : Γ ⊢[PRAAx] distanceBounded (qmul (power Y (num 4)) Z) qone (num 65) D :=
    distance_congr (.eqRefl _) (qmul_one_right _ qone_canonical) (by ipra_ring) (.eqRefl _)
      (product_distance _ _ _ _ _ _ _ _ _ hD dy hr bz cap)
  have allNear : Γ ⊢[PRAAx] distanceBounded (eulerCombination X Y Z) qone (num 449) D :=
    distance_congr (.eqRefl _) (qmul_one_right _ qone_canonical) (by ipra_ring) (.eqRefl _)
      (product_distance _ _ _ _ _ _ _ _ _ hD dx prodNear prodCap cap)
  have paid : Γ ⊢[PRAAx] le (num 449*num 4) (one*D) :=
    le_of_eq_add (d := num 252) (by dsimp only [D]; ipra_ring)
  exact distance_congr (combination_product p q r u v w).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hD h4 paid allNear)

/-- The three common-clock factor relations can use their original
7/2^s error once s reaches fourteen. -/
theorem product_near_one_dyadic (p q r u v w s : PTm n)
    (hs : Γ ⊢[PRAAx] le (num 14) s)
    (hp : Γ ⊢[PRAAx] distanceBounded (qmul p u) qone (num 7) (unit s))
    (hq : Γ ⊢[PRAAx] distanceBounded (qmul q v) qone (num 7) (unit s))
    (hr : Γ ⊢[PRAAx] distanceBounded (qmul r w) qone (num 7) (unit s)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (eulerCombination p q r) (eulerCombination u v w)) qone one (num 4) := by
  have lower : Γ ⊢[PRAAx] le (num 16384) (unit s) :=
    le_congr (pw_numeral 2 14) (.eqRefl _) (pw_le_pw_exp (Common.one_le_succ one) hs)
  have pay : Γ ⊢[PRAAx] le (num 7*num 2048) (one*unit s) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (le_trans (le_of_eq_add (d := num 2048) (by ipra_ring)) lower)
  have hD : Γ ⊢[PRAAx] le one (num 2048 : PTm n) := Common.one_le_succ (num 2047)
  exact product_near_one p q r u v w
    (distance_radius_mono _ _ _ _ _ _ (unit_positive s) hD pay hp)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive s) hD pay hq)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive s) hD pay hr)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerProductTransport
