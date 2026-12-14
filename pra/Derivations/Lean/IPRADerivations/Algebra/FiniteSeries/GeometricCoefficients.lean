import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic

/-! # A geometric series with a periodic tail in a finite coefficient algebra -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def geomArgs (p F R S A : PTm n) := pairT (pairT p F) (pairT (pairT R S) A)
omit [Coefficients] in
ipra_subst geomArgs

def geomBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  coeffPower (fstT a) (sndT a) (fstT b) (sndT b) (sndT (sndT (var 1))) (var 0)

theorem geom_at (p F R S A h : PTm n) :
    Γ ⊢[PRAAx] inst2 geomBody h (geomArgs p F R S A) ≐ coeffPower p F R S A h := by
  ipra_eval [geomBody,geomArgs,subst_coeffPower]

def geomTailBody : PTm 2 :=
  let x := fstT (var 1)
  let a := fstT x
  let b := fstT (sndT x)
  coeffMul (fstT a) (sndT a) (fstT b) (sndT b)
    (coeffPower (fstT a) (sndT a) (fstT b) (sndT b) (sndT (sndT x)) (var 0)) (sndT (var 1))

theorem geom_tail_at (p F R S A D h : PTm n) :
    Γ ⊢[PRAAx] inst2 geomTailBody h (pairT (geomArgs p F R S A) D) ≐
      coeffMul p F R S (coeffPower p F R S A h) D := by
  ipra_eval [geomTailBody,geomArgs,subst_coeffMul,subst_coeffPower]

/-- D = 1 + A D expresses invertibility of 1 - A without subtraction. -/
theorem geom_step (p F R S A D h : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (sep : Γ ⊢[PRAAx] D ≐ coeffAdd p F (coeffUnit p F R S) (coeffMul p F R S A D)) :
    let mul := coeffMul p F R S
    let power := coeffPower p F R S A
    Γ ⊢[PRAAx] mul (power h) D ≐ coeffAdd p F (power h) (mul (power (succ h)) D) := by
  intro mul power
  have pos := le_trans Common.one_le_two hp
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) sep).eqTrans ?_
  refine (mul_add_vec _ _ _ _ _ _ _ pos).eqTrans (sum_congr _ _ ?_ ?_)
  · exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (coeff_power_unit _ _ _ _ _ _ hp hF hR)
  · exact (coeff_mul_assoc _ _ _ _ _ _ _ hp hF hR).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (coeff_power_succ _ _ _ _ _ _).eqSymm (.eqRefl _))

variable [ModularCoefficients]

theorem geom_sum_zero (p F R S A D m : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (period : Γ ⊢[PRAAx] coeffPower p F R S A m ≐ coeffUnit p F R S)
    (sep : Γ ⊢[PRAAx] D ≐ coeffAdd p F (coeffUnit p F R S) (coeffMul p F R S A D)) :
    Γ ⊢[PRAAx] coeffSum geomBody p F m (geomArgs p F R S A) ≐ coeffZero p F := by
  refine fold_periodic_product geomBody geomTailBody p F R S m _ (pairT (geomArgs p F R S A) D)
    _ _ (le_trans Common.one_le_two hp) (geom_tail_at _ _ _ _ _ _ _) ?_ ?_
  · refine (geom_tail_at _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (geom_tail_at _ _ _ _ _ _ _).eqSymm)
    exact mul_pair_congr _ _ _ _ (period.eqTrans (coeff_power_zero _ _ _ _ _).eqSymm) (.eqRefl _)
  · ipra_enter [_hi] with [hp,hF,hR,sep] using [subst_geomArgs,pw,subst_coeffAdd,subst_coeffUnit,subst_coeffMul]
    refine (geom_tail_at _ _ _ _ _ _ _).eqTrans ((geom_step _ _ _ _ _ _ _ hp hF hR sep).eqTrans ?_)
    exact sum_congr _ _ (geom_at _ _ _ _ _ _).eqSymm (geom_tail_at _ _ _ _ _ _ _).eqSymm

#print axioms geom_at
#print axioms geom_tail_at
#print axioms geom_step
#print axioms geom_sum_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
