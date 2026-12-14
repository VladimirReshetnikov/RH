import IPRADerivations.Algebra.FiniteSeries.DilationDescent
import IPRADerivations.Algebra.FiniteSeries.Frobenius

/-! # Extend scalar compatibility from one to every natural number

Scaling a raw coefficient by one can change its code. Once a
coefficient homomorphism commutes with this normalization, all
natural scalars follow by additivity. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_scale_succ (q F m A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F (succ m) A ≐ coeffAdd q F
      (coeffScale q F m A) (coeffScale q F one A) := by
  ipra_rw [succ_eq_add_one] using [subst_coeffScale]
  exact scalar_add_vec _ _ _ _ _ hq

variable [ModularCoefficients]

theorem coeff_map_scale_of_one (f : PTm 2) (Q F R S q J r t x m A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q F R S q J r t x)
    (base : Γ ⊢[PRAAx] inst2 f (coeffScale Q F one A) x ≐ coeffScale q J one (inst2 f A x)) :
    Γ ⊢[PRAAx] inst2 f (coeffScale Q F m A) x ≐ coeffScale q J m (inst2 f A x) := by
  ipra_induct m using [subst_inst2,subst_coeffScale]
  · refine (congrInst2 f (ModularCoefficients.coeff_scale_dvd _ _ _ _ hQ (rem_zero _)) (.eqRefl _)).eqTrans ?_
    exact hom.andE₁.eqTrans (ModularCoefficients.coeff_scale_dvd _ _ _ _ hq (rem_zero _)).eqSymm
  · ipra_step [ih] with [hQ,hq,hom,base] using [subst_inst2,subst_coeffScale,subst_coeffHom]
    refine (congrInst2 f (coeff_scale_succ _ _ _ _ hQ) (.eqRefl _)).eqTrans ?_
    refine (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    exact (sum_congr _ _ ih base).eqTrans (coeff_scale_succ _ _ _ _ hq).eqSymm

theorem hom_nat_scale_of_one (f : PTm 2) (Q F R S q J r t x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q F R S q J r t x)
    (base : Γ ⊢[PRAAx] homScale f Q F q J x one one) :
    Γ ⊢[PRAAx] homNatScale f Q F q J x := by
  unfold homNatScale homScale
  ipra_enter [] with [hQ,hq,hom,base] using [subst_coeffHom,subst_homScale]
  ipra_enter [] with [hQ,hq,hom,base] using [subst_coeffHom,subst_homScale]
  exact coeff_map_scale_of_one f _ _ _ _ _ _ _ _ _ _ _ hQ hq hom
    (coeff_map_scale f _ _ _ _ _ _ _ _ base)

#print axioms coeff_scale_succ
#print axioms coeff_map_scale_of_one
#print axioms hom_nat_scale_of_one

end LeanProofs.IPRA.Algebra.FiniteSeries
