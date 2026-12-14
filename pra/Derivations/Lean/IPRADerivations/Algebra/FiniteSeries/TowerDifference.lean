import IPRADerivations.Algebra.FiniteSeries.TowerKernel
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction

/-! # Dividing the difference of two tower evaluations by X^I

Subtraction is implemented by the scalar q−1. Low rows need only
agree up to an explicit multiple of p. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def towerDifference (q F D A B : PTm n) := jetAdd q F D A (jetScale q F D (pred q) B)
omit [Coefficients] in
ipra_subst towerDifference [subst_jetAdd,subst_jetScale]

theorem tower_eval_sub (q F R S X D A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] towerEval q F R S X D (towerDifference q F D A B) ≐
      coeffAdd q F (towerEval q F R S X D A) (coeffScale q F (pred q) (towerEval q F R S X D B)) :=
  (tower_eval_add _ _ _ _ _ _ _ _ hq).eqTrans
    (sum_congr _ _ (.eqRefl _) (tower_eval_scale _ _ _ _ _ _ _ _ hq hF))

private theorem scale_reduced (q F a A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F a A) ≐ coeffScale q F a A := by
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [one_mul] using [subst_coeffScale]

theorem tower_difference_at (q F D A B j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] coeffScale q F one (entry (towerDifference q F D A B) j) ≐
      coeffAdd q F (coeffScale q F one (entry A j))
        (coeffScale q F (pred q) (coeffScale q F one (entry B j))) := by
  have row := (jet_add_at q F D A (jetScale q F D (pred q) B) j hj).eqTrans
    (sum_congr _ _ (.eqRefl _) (jet_scale_at _ _ _ _ _ _ hj))
  refine (scalar_right_congr _ _ _ row).eqTrans ((scalar_sum_vec _ _ _ _ _ hq).eqTrans ?_)
  refine sum_congr _ _ (.eqRefl _) (Prf.eqTrans (scale_reduced _ _ _ _ hq) ?_)
  refine Prf.eqSymm ((scale_mul _ _ _ _ _ hq).eqTrans ?_)
  ipra_rw [Common.mul_one_right] using [subst_coeffScale]

variable [ModularCoefficients]

private theorem tower_difference_low (q F D A B j p H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j D)
    (eq : Γ ⊢[PRAAx] coeffScale q F one (entry A j) ≐
      coeffAdd q F (entry B j) (coeffScale q F p (entry H j))) :
    Γ ⊢[PRAAx] coeffScale q F one (entry (towerDifference q F D A B) j) ≐
      coeffScale q F p (entry H j) := by
  refine (tower_difference_at _ _ _ _ _ _ hq hj).eqTrans ?_
  refine Prf.eqSymm (coeff_sub_of_add _ _ _ _ _ hq
    (scale_reduced _ _ _ _ hq) (scale_reduced _ _ _ _ hq) ?_)
  refine (add_comm_vec _ _ _ _).eqTrans ?_
  refine (sum_congr _ _ (.eqRefl _) (scale_reduced _ _ _ _ hq).eqSymm).eqTrans ?_
  refine (scalar_sum_vec _ _ _ _ _ hq).eqSymm.eqTrans ?_
  exact (scalar_right_congr _ _ _ eq.eqSymm).eqTrans (scale_reduced _ _ _ _ hq)

theorem tower_kernel_sub (q F R S X p D I U V A B H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hI : Γ ⊢[PRAAx] le I D)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift A) (var 0)) ≐
        coeffAdd (Syn.shift q) (Syn.shift F) (entry (Syn.shift B) (var 0))
          (coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift p) (entry (Syn.shift H) (var 0))))) :
    Γ ⊢[PRAAx] coeffAdd q F (towerEval q F R S X D A)
        (coeffScale q F (pred q) (towerEval q F R S X D B)) ≐
      coeffMul q F R S (coeffPower q F R S X I)
        (towerQuotient q F R S X D I V (towerDifference q F D A B) H) := by
  have pos := le_trans Common.one_le_two hq
  refine (tower_eval_sub _ _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans ?_
  refine tower_kernel _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hI root inv ?_
  ipra_enter [hj] with [pos,hI] using [subst_towerDifference]
  exact tower_difference_low _ _ _ _ _ _ _ _ pos (lt_of_lt_of_le hj hI) (low.allOpen.wk.impE hj)

theorem tower_kernel_add (q F R S X p D I U V A B H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hI : Γ ⊢[PRAAx] le I D)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift A) (var 0)) ≐
        coeffAdd (Syn.shift q) (Syn.shift F) (entry (Syn.shift B) (var 0))
          (coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift p) (entry (Syn.shift H) (var 0))))) :
    Γ ⊢[PRAAx] towerEval q F R S X D A ≐ coeffAdd q F (towerEval q F R S X D B)
      (coeffMul q F R S (coeffPower q F R S X I)
        (towerQuotient q F R S X D I V (towerDifference q F D A B) H)) := by
  have pos := le_trans Common.one_le_two hq
  have norm (T : PTm n) : Γ ⊢[PRAAx] coeffScale q F one (towerEval q F R S X D T) ≐
      towerEval q F R S X D T := by
    have e := tower_eval_unit q F R S X D T hq hF hR
    exact (scalar_right_congr _ _ _ e.eqSymm).eqTrans ((one_product _ _ _ _ _ _ pos).eqTrans e)
  have sub := tower_kernel_sub _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hI root inv low
  exact (coeff_add_of_sub _ _ _ _ _ pos (norm B) (norm A) sub.eqSymm).eqSymm.eqTrans
    (add_comm_vec _ _ _ _)

theorem tower_difference_quotient_zero (q F R S X D I V A B H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hI : Γ ⊢[PRAAx] le I D)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift A) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift B) (var 0))))
    (hH : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift H) (var 0)) ≐
        coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] towerQuotient q F R S X D I V (towerDifference q F D A B) H ≐ coeffZero q F := by
  refine tower_quotient_zero _ _ _ _ _ _ _ _ _ _ hq hF hI ?_ hH
  ipra_enter [hj] with [hq] using [subst_towerDifference]
  refine (tower_difference_at _ _ _ _ _ _ hq hj).eqTrans ?_
  exact (sum_congr _ _ (rows.allOpen.wk.impE hj) (.eqRefl _)).eqTrans
    (coeff_add_inverse _ _ _ hq (scale_reduced _ _ _ _ hq))

#print axioms tower_eval_sub
#print axioms tower_difference_at
#print axioms tower_kernel_sub
#print axioms tower_kernel_add
#print axioms tower_difference_quotient_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
