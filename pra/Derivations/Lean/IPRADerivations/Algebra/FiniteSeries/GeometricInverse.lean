import IPRADerivations.Algebra.FiniteSeries.GeometricCoefficients

/-! # Inverting one minus a nilpotent coefficient

The geometric sum stops at the first supplied vanishing power.
The proof uses the additive identity only on the sum itself,
so the input need not be a normalized code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def geometric (q F R S N t : PTm n) :=
  coeffSum geomBody q F t (geomArgs q F R S N)
omit [Coefficients] in
ipra_subst geometric [subst_coeffSum,subst_geomArgs]

theorem geometric_succ (q F R S N t : PTm n) :
    Γ ⊢[PRAAx] geometric q F R S N (succ t) ≐
      coeffAdd q F (geometric q F R S N t) (coeffPower q F R S N t) :=
  (coeff_sum_succ _ _ _ _ _).eqTrans (sum_congr _ _ (.eqRefl _) (geom_at _ _ _ _ _ _))

theorem geometric_step (q F R S N t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S N (geometric q F R S N t)) ≐
      geometric q F R S N (succ t) := by
  ipra_induct t using [subst_coeffAdd,subst_coeffUnit,subst_coeffMul,subst_geometric]
  · refine Prf.eqTrans ?_ (geometric_succ _ _ _ _ _ _).eqSymm
    have z := coeff_sum_zero (Γ := Γ) geomBody q F (geomArgs q F R S N)
    refine (add_comm_vec _ _ _ _).eqTrans (sum_congr _ _ ?_ (coeff_power_zero _ _ _ _ _).eqSymm)
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) z).eqTrans ((empty_product _ _ _ _ _).eqTrans z.eqSymm)
  · ipra_step [ih] with [hq,hF] using [subst_coeffAdd,subst_coeffUnit,subst_coeffMul,subst_geometric]
    refine (sum_congr _ _ (.eqRefl _) (mul_pair_congr _ _ _ _ (.eqRefl _)
      (geometric_succ _ _ _ _ _ _))).eqTrans ?_
    refine (sum_congr _ _ (.eqRefl _) (mul_add_vec _ _ _ _ _ _ _ hq)).eqTrans ?_
    refine (add_assoc_vec _ _ _ _ _ hq).eqSymm.eqTrans (Prf.eqTrans ?_ (geometric_succ _ _ _ _ _ _).eqSymm)
    exact sum_congr _ _ ih ((coeff_mul_comm _ _ _ _ _ _ hq hF).eqTrans (coeff_power_succ _ _ _ _ _ _).eqSymm)

private theorem geometric_reduced (q F R S N t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffZero q F) (geometric q F R S N t) ≐ geometric q F R S N t := by
  ipra_induct t using [subst_coeffAdd,subst_coeffZero,subst_geometric]
  · unfold geometric
    ipra_rw [coeff_sum_zero] using [subst_coeffAdd]
    exact empty_add_empty _ _
  · ipra_step [ih] with [hq] using [subst_coeffAdd,subst_coeffZero,subst_geometric]
    ipra_rw [geometric_succ,(add_assoc_vec _ _ _ _ _ hq).eqSymm,ih] using [subst_coeffAdd]

theorem geometric_inverse (q F R S N t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (nil : Γ ⊢[PRAAx] coeffPower q F R S N t ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S N (geometric q F R S N t)) ≐
      geometric q F R S N t := by
  refine (geometric_step _ _ _ _ _ _ hq hF).eqTrans ((geometric_succ _ _ _ _ _ _).eqTrans ?_)
  exact (sum_congr _ _ (.eqRefl _) nil).eqTrans
    ((add_comm_vec _ _ _ _).eqTrans (geometric_reduced _ _ _ _ _ _ hq))

#print axioms subst_geometric
#print axioms geometric_succ
#print axioms geometric_step
#print axioms geometric_inverse

end LeanProofs.IPRA.Algebra.FiniteSeries
