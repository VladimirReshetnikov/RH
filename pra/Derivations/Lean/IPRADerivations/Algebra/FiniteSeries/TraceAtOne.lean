import IPRADerivations.Algebra.FiniteSeries.UniformTrace
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # Evaluating a cyclic polynomial at the identity

The output is a scalar in every coefficient algebra. Compute its
multiplier as the sum of the original natural coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem fold_scalar_multiples (f g : PTm 2) (q F m x y V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        coeffScale (Syn.shift q) (Syn.shift F) (inst2 g (var 0) (Syn.shift y)) (Syn.shift V))) :
    Γ ⊢[PRAAx] coeffSum f q F m x ≐ coeffScale q F (ap2 (sumF g) m y) V := by
  ipra_induct_upto m using [subst_coeffSum,subst_coeffScale,subst_ap2]
  · ipra_rw [sum_zero] using [subst_coeffScale]
    exact (coeff_sum_zero _ _ _ _).eqTrans
      (ModularCoefficients.coeff_scale_dvd _ _ _ _ hq (rem_zero _)).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_coeffSum,subst_coeffScale,subst_ap2]
    ipra_rw [sum_succ'] using [subst_coeffScale]
    refine (coeff_sum_succ _ _ _ _ _).eqTrans ?_
    exact (sum_congr _ _ ih (rows.allOpen.wk2.impE hi)).eqTrans (scalar_add_vec _ _ _ _ _ hq).eqSymm

def traceAtOne (A m : PTm n) := ap2 (sumF (entry (var 1) (var 0))) m A
omit [Coefficients] [ModularCoefficients] in
ipra_subst traceAtOne [subst_ap2]

theorem trace_at_one (q F R S Z A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] inst2 (doubleFoldBody traceRow) zero (doubleFoldData q F m (traceArgs q F R S Z A)) ≐
      coeffScale q F (traceAtOne A m) (coeffUnit q F R S) := by
  refine (double_fold_at _ _ _ _ _ _).eqTrans ?_
  refine fold_scalar_multiples _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi] with [hq,hF,hR] using [subst_traceArgs,subst_coeffUnit,pw]
  simp only [inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine (trace_row_at _ _ _ _ _ _ _ _).eqTrans (scalar_right_congr _ _ _ ?_)
  exact (coeff_power_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl _)).eqTrans
    (coeff_unit_power _ _ _ _ _ hq hF hR)

#print axioms fold_scalar_multiples
#print axioms trace_at_one

end LeanProofs.IPRA.Algebra.FiniteSeries
