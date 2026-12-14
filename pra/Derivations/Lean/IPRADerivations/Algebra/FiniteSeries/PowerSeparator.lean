import IPRADerivations.Algebra.FiniteSeries.SeparationLift

/-! # Descending separation from a power

Given D with (1−Aʲ)D = 1 + pV, multiply D by the finite
geometric sum for A to get a separator for A itself.
Normalization by the coefficient unit absorbs unreduced inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def separatorSum (q F R S A D j : PTm n) :=
  coeffSum geomTailBody q F j (pairT (geomArgs q F R S A) D)
omit [Coefficients] in
ipra_subst separatorSum [subst_coeffSum,subst_geomArgs]

theorem separator_sum_succ (q F R S A D j : PTm n) :
    Γ ⊢[PRAAx] separatorSum q F R S A D (succ j) ≐
      coeffAdd q F (separatorSum q F R S A D j) (coeffMul q F R S (coeffPower q F R S A j) D) :=
  (coeff_sum_succ _ _ _ _ _).eqTrans (sum_congr _ _ (.eqRefl _) (geom_tail_at _ _ _ _ _ _ _))

theorem separator_sum_step (q F R S A D j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] separatorSum q F R S A D (succ j) ≐
      coeffAdd q F (mul (coeffUnit q F R S) D) (mul A (separatorSum q F R S A D j)) := by
  intro mul
  unfold mul
  ipra_induct j using [subst_separatorSum,subst_coeffAdd,subst_coeffMul,subst_coeffUnit]
  · have z : Γ ⊢[PRAAx] separatorSum q F R S A D zero ≐ coeffZero q F := coeff_sum_zero _ _ _ _
    ipra_rw [separator_sum_succ,z,coeff_power_zero,empty_product] using
      [subst_separatorSum,subst_coeffAdd,subst_coeffMul]
    exact add_comm_vec _ _ _ _
  · ipra_step [ih] with [hq,hF,hR] using
      [subst_separatorSum,subst_coeffAdd,subst_coeffMul,subst_coeffUnit,pw]
    have pos := le_trans Common.one_le_two hq
    refine (separator_sum_succ _ _ _ _ _ _ _).eqTrans ((sum_congr _ _ ih (.eqRefl _)).eqTrans ?_)
    refine (add_assoc_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
    refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (.eqRefl _) (separator_sum_succ _ _ _ _ _ _ _)).eqSymm
    refine Prf.eqTrans ?_ (mul_add_vec _ _ _ _ _ _ _ pos).eqSymm
    refine sum_congr _ _ (.eqRefl _) ?_
    refine (mul_pair_congr _ _ _ _ (coeff_power_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ pos hF) (.eqRefl _)).eqTrans
      (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR)

theorem separation_error_intro (p k F R S A D V : PTm n)
    (eq : Γ ⊢[PRAAx] separationEquation p k F R S A D V) :
    Γ ⊢[PRAAx] separationError p k F R S A := by
  unfold separationError
  refine .exI D (.exI V ?_)
  simp [Syn.subst_subst,Syn.subst_shift,Syn.up_succ,Syn.inst_zero,subst_separationEquation]
  exact eq

variable [ModularCoefficients]

theorem separator_sum_equation (p k F R S A D V j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (eq : Γ ⊢[PRAAx] separationEquation p k F R S (coeffPower (pw p k) F R S A j) D V) :
    let q := pw p k
    Γ ⊢[PRAAx] separationEquation p k F R S A
      (coeffAdd q F (separatorSum q F R S A D j) (coeffZero q F))
      (coeffMul q F R S (coeffUnit q F R S) V) := by
  let q := pw p k
  let mul := coeffMul q F R S
  let U := coeffUnit q F R S
  let T := separatorSum q F R S A D j
  let B := mul (coeffPower q F R S A j) D
  let H := coeffAdd q F U (coeffScale q F p (mul U V))
  have hq := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have mid : Γ ⊢[PRAAx] mul U D ≐ coeffAdd q F H B := by
    unfold separationEquation at eq
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) eq).eqTrans ?_
    refine (mul_add_vec _ _ _ _ _ _ _ pos).eqTrans (sum_congr _ _ ?_ ?_)
    · exact (mul_add_vec _ _ _ _ _ _ _ pos).eqTrans
        (sum_congr _ _ (unit_square _ _ _ _ hq hF hR) (coeff_scalar_right _ _ _ _ _ _ _ pos hF))
    · exact (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
        (mul_pair_congr _ _ _ _ (coeff_power_unit _ _ _ _ _ _ hq hF hR) (.eqRefl _))
  have bal : Γ ⊢[PRAAx] coeffAdd q F T B ≐ coeffAdd q F (coeffAdd q F H (mul A T)) B := by
    refine (separator_sum_succ _ _ _ _ _ _ _).eqSymm.eqTrans ?_
    refine (separator_sum_step _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    refine (sum_congr _ _ mid (.eqRefl _)).eqTrans ?_
    exact (add_assoc_vec _ _ _ _ _ pos).eqTrans
      ((sum_congr _ _ (.eqRefl _) (add_comm_vec _ _ _ _)).eqTrans
        (add_assoc_vec _ _ _ _ _ pos).eqSymm)
  refine (coeff_cancel_right _ _ _ _ _ pos (one_product _ _ _ _ _ _ pos) bal).eqTrans ?_
  refine (add_assoc_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  exact (sum_congr _ _ (.eqRefl _) (empty_product _ _ _ _ _).eqSymm).eqTrans
    (mul_add_vec _ _ _ _ _ _ _ pos).eqSymm

theorem separation_error_of_power (p k F R S A j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (sep : Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S A j)) :
    Γ ⊢[PRAAx] separationError p k F R S A := by
  unfold separationError at sep
  ipra_obtain row := sep with [hp,hk,hF,hR] using [subst_separationError,pw]
  ipra_obtain eq := row with [hp,hk,hF,hR] using [subst_separationError,pw]
  exact separation_error_intro _ _ _ _ _ _ _ _ (separator_sum_equation _ _ _ _ _ _ _ _ _ hp hk hF hR eq)

#print axioms subst_separatorSum
#print axioms separator_sum_succ
#print axioms separator_sum_step
#print axioms separation_error_intro
#print axioms separator_sum_equation
#print axioms separation_error_of_power

end LeanProofs.IPRA.Algebra.FiniteSeries
