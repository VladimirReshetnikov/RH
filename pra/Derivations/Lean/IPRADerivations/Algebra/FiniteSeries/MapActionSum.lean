import IPRADerivations.Algebra.FiniteSeries.CoefficientMap

/-! # Additive maps applied to a finite sum with a fixed multiplier

Only the individual terms have to respect the action. In particular
the additive map itself need not preserve multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def coeffAdditive (φ : PTm 2) (q F J x : PTm n) :=
  inst2 φ (coeffZero q F) x ≐ coeffZero q J ⋏
    Fm.all (Fm.all (homAdd φ (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
      (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift J)) (Syn.shift (Syn.shift x))
      (var 1) (var 0)))
omit [Coefficients] in
ipra_subst coeffAdditive [subst_inst2,subst_coeffZero,subst_homAdd,Syn.subst_shift,Syn.shift_subst]

theorem coeff_additive_at (φ : PTm 2) (q F J x A B : PTm n)
    (h : Γ ⊢[PRAAx] coeffAdditive φ q F J x) :
    Γ ⊢[PRAAx] inst2 φ (coeffAdd q F A B) x ≐ coeffAdd q J (inst2 φ A x) (inst2 φ B x) := by
  have law := h.andE₂
  change Γ ⊢[PRAAx] homAdd φ q F q J x A B
  ipra_elims law at [A,B] using [subst_homAdd]

theorem map_additive_sum (φ f g : PTm 2) (q F J x N y z : PTm n)
    (h : Γ ⊢[PRAAx] coeffAdditive φ q F J x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 φ (inst2 f (var 0) (Syn.shift y)) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] inst2 φ (coeffSum f q F N y) x ≐ coeffSum g q J N z := by
  ipra_induct_upto N using [subst_inst2,subst_coeffSum]
  · ipra_rw [coeff_sum_zero f,coeff_sum_zero g] using [subst_inst2]
    exact h.andE₁
  · ipra_step [ih,hi] with [h] using [subst_coeffAdditive,subst_inst2,subst_coeffSum]
    ipra_rw [coeff_sum_succ f,coeff_sum_succ g] using [subst_inst2]
    exact (coeff_additive_at _ _ _ _ _ _ _ h).eqTrans (sum_congr _ _ ih (rows.allOpen.wk2.impE hi))

theorem map_action_sum (φ f g : PTm 2) (q F R S J r s x B Z N y z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] coeffAdditive φ q F J x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 φ (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift B) (inst2 f (var 0) (Syn.shift y))) (Syn.shift x) ≐
      coeffMul (Syn.shift q) (Syn.shift J) (Syn.shift r) (Syn.shift s)
        (Syn.shift Z) (inst2 g (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] inst2 φ (coeffMul q F R S B (coeffSum f q F N y)) x ≐
      coeffMul q J r s Z (coeffSum g q J N z) := by
  ipra_induct_upto N using [subst_inst2,subst_coeffMul,subst_coeffSum]
  · ipra_rw [coeff_sum_zero f,coeff_sum_zero g,empty_product,empty_product]
      using [subst_inst2,subst_coeffMul]
    exact h.andE₁
  · ipra_step [ih,hi] with [hq,h] using [subst_coeffAdditive,subst_inst2,subst_coeffMul,subst_coeffSum]
    ipra_rw [coeff_sum_succ f,coeff_sum_succ g,mul_add_vec _ _ _ _ _ _ _ hq,mul_add_vec _ _ _ _ _ _ _ hq]
      using [subst_inst2,subst_coeffMul]
    exact (coeff_additive_at _ _ _ _ _ _ _ h).eqTrans (sum_congr _ _ ih (rows.allOpen.wk2.impE hi))

#print axioms coeff_additive_at
#print axioms map_additive_sum
#print axioms map_action_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
