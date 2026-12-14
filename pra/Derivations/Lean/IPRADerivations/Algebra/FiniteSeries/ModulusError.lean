import IPRADerivations.Algebra.FiniteSeries.CoefficientRemainder
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Foundations.Iteration

/-! # Iterate the quadratic error in a power by the modulus

If the original unit is 1 + V, its q-th power is 1 plus a multiple
of V². The recurrence computes this error without subtraction. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.TraceInvariant (run run_zero run_succ)
open LeanProofs.IPRA.Foundations.Iteration (subst_run orbit orbit_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def errorStep : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let mul := coeffMul (fstT a) (sndT a) (fstT b) (sndT b)
  let r := coeffRemainder (fstT a) (sndT a) (fstT b) (sndT b) (var 0) (fstT a)
  mul (mul (var 0) (var 0)) r

def modulusError (q F R S V i : PTm n) :=
  run errorStep i V (pairT (pairT q F) (pairT R S))
omit [Coefficients] in
ipra_subst modulusError [subst_run]

theorem modulus_error_zero (q F R S V : PTm n) :
    Γ ⊢[PRAAx] modulusError q F R S V zero ≐ V :=
  run_zero _ _ _

theorem modulus_error_succ (q F R S V i : PTm n) :
    let D := modulusError q F R S V i
    Γ ⊢[PRAAx] modulusError q F R S V (succ i) ≐
      coeffMul q F R S (coeffMul q F R S D D) (coeffRemainder q F R S D q) := by
  dsimp only
  refine (run_succ _ _ _ _).eqTrans ?_
  ipra_eval [errorStep,subst_coeffMul,subst_coeffRemainder]

theorem modulus_error_fixed (q F R S V i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) V ≐ V) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (modulusError q F R S V i) ≐
      modulusError q F R S V i := by
  ipra_induct i using [subst_modulusError,subst_coeffMul,subst_coeffUnit]
  · ipra_rw [modulus_error_zero] using [subst_coeffMul]
    exact fix
  · ipra_step [ih] with [hq,hF,hR] using [subst_modulusError,subst_coeffMul,subst_coeffUnit,pw]
    ipra_rw [modulus_error_succ] using [subst_coeffMul]
    refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (mul_pair_congr _ _ _ _ ?_ (.eqRefl _))
    exact (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (mul_pair_congr _ _ _ _ ih (.eqRefl _))

variable [ModularCoefficients]

theorem coeff_power_error (q F R S V i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) V ≐ V) :
    let U := coeffUnit q F R S
    Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F U V) (pw q i) ≐
      coeffAdd q F U (modulusError q F R S V i) := by
  dsimp only
  ipra_induct i using [subst_modulusError,pw,subst_coeffAdd,subst_coeffPower]
  · ipra_rw [pw_zero,modulus_error_zero] using [subst_coeffAdd,subst_coeffPower]
    refine (coeff_power_succ _ _ _ _ _ zero).eqTrans ?_
    refine (mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact (mul_add_vec _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans
      (sum_congr _ _ (unit_square _ _ _ _ hq hF hR) fix)
  · ipra_step [ih] with [hq,hF,hR,fix] using [subst_modulusError,pw,subst_coeffAdd,
      subst_coeffMul,subst_coeffUnit,subst_coeffPower]
    ipra_rw [pw_succ] using [subst_coeffPower]
    refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    refine (coeff_power_congr _ _ _ _ ih (.eqRefl _)).eqTrans ?_
    exact (coeff_modulus_expansion _ _ _ _ _ hq hF hR
      (modulus_error_fixed _ _ _ _ _ _ hq hF hR fix)).eqTrans
        (sum_congr _ _ (.eqRefl _) (modulus_error_succ _ _ _ _ _ _).eqSymm)

#print axioms modulus_error_zero
#print axioms modulus_error_succ
#print axioms modulus_error_fixed
#print axioms coeff_power_error

end LeanProofs.IPRA.Algebra.FiniteSeries
