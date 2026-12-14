import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic

/-! # Constant sums of scaled modular coefficients -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Summing the same scalar multiple `m` times multiplies its scalar by `m`.
The underlying coefficient code need not be reduced. -/
theorem fold_constant_scale (f : PTm 2) (p F m x a C : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        coeffScale (Syn.shift p) (Syn.shift F) (Syn.shift a) (Syn.shift C))) :
    Γ ⊢[PRAAx] coeffSum f p F m x ≐ coeffScale p F (m*a) C := by
  ipra_induct_upto m using [subst_coeffSum,subst_coeffScale]
  · ipra_rw [zero_mul] using [subst_coeffScale]
    exact (coeff_sum_zero _ _ _ _).eqTrans
      (ModularCoefficients.coeff_scale_dvd _ _ _ _ hp (rem_zero _)).eqSymm
  · ipra_step [ih,hi] with [hp] using [subst_coeffSum,subst_coeffScale]
    ipra_rw [succ_mul] using [subst_coeffScale]
    refine (coeff_sum_succ _ _ _ _ _).eqTrans ?_
    exact (sum_congr _ _ ih (h.allOpen.wk2.impE hi)).eqTrans (scalar_add_vec _ _ _ _ _ hp).eqSymm

#print axioms fold_constant_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
