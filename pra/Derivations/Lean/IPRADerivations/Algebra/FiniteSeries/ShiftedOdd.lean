import IPRADerivations.Algebra.FiniteSeries.ShiftedRetraction

/-! # Killing odd polynomials in a quadratic generator

Vanishing on the odd powers through degree 2m + 1 suffices for
vanishing on Y times (1 + Y²)^m. Only additivity and compatibility
with the natural scalars are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_action_zero (φ f : PTm 2) (q F R S J x B N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (add : Γ ⊢[PRAAx] coeffAdditive φ q F J x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 φ (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift B) (inst2 f (var 0) (Syn.shift y))) (Syn.shift x) ≐
      coeffZero (Syn.shift q) (Syn.shift J))) :
    Γ ⊢[PRAAx] inst2 φ (coeffMul q F R S B (coeffSum f q F N y)) x ≐ coeffZero q J := by
  refine Prf.eqTrans (map_action_sum φ f f q F R S J zero zero x B (coeffZero q J)
    N y y hq add ?_) (empty_left_product _ _ _ _ _)
  ipra_enter [hi] using [subst_coeffZero]
  exact (rows.allOpen.wk.impE hi).eqTrans (empty_left_product _ _ _ _ _).eqSymm

theorem map_action_scale_zero (φ : PTm 2) (q F R S J x B a A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (scale : Γ ⊢[PRAAx] homNatScale φ q F q J x)
    (van : Γ ⊢[PRAAx] inst2 φ (coeffMul q F R S B A) x ≐ coeffZero q J) :
    Γ ⊢[PRAAx] inst2 φ (coeffMul q F R S B (coeffScale q F a A)) x ≐ coeffZero q J := by
  refine (congrInst2 φ (coeff_scalar_right _ _ _ _ _ _ _ hq hF) (.eqRefl _)).eqTrans ?_
  refine (coeff_map_scale _ _ _ _ _ _ _ _ _ (hom_nat_scale_at φ _ _ _ _ _ _ scale)).eqTrans ?_
  exact (scalar_right_congr _ _ _ van).eqTrans (scalar_zero_vec _ _ _)

theorem odd_power_product (q F R S Y i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S Y (coeffPower q F R S Y (two*i)) ≐
      coeffPower q F R S Y (two*i+one) :=
  (coeff_mul_comm _ _ _ _ _ _ hq hF).eqTrans
    ((coeff_power_succ _ _ _ _ _ _).eqSymm.eqTrans
      (coeff_power_congr _ _ _ _ (.eqRefl _) (succ_eq_add_one _)))

theorem map_odd_shifted_power (φ : PTm 2) (q F R S J x Y m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (add : Γ ⊢[PRAAx] coeffAdditive φ q F J x)
    (scale : Γ ⊢[PRAAx] homNatScale φ q F q J x)
    (odd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 φ (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift Y) (two * var 0 + one)) (Syn.shift x) ≐
      coeffZero (Syn.shift q) (Syn.shift J))) :
    Γ ⊢[PRAAx] inst2 φ (coeffMul q F R S Y (coeffPower q F R S (shiftedSquare q F R S Y) m)) x ≐
      coeffZero q J := by
  have pos := le_trans Common.one_le_two hq
  refine (congrInst2 φ (mul_pair_congr _ _ _ _ (.eqRefl _)
    (binomial _ _ _ _ _ _ _ hq hF hR)) (.eqRefl _)).eqTrans ?_
  refine map_action_zero φ rowBody _ _ _ _ _ _ _ _ _ pos add ?_
  ipra_enter [hi] with [hq,pos,hF,hR,scale]
    using [subst_rowData,subst_coeffPower,subst_coeffUnit,subst_homNatScale,pw]
  refine (congrInst2 φ (mul_pair_congr _ _ _ _ (.eqRefl _)
    ((row_body_at _ _ _ _ _ _ _ _).eqTrans (shifted_cell _ _ _ _ _ _ _ hq hF hR))) (.eqRefl _)).eqTrans ?_
  refine map_action_scale_zero _ _ _ _ _ _ _ _ _ _ pos hF scale ?_
  exact (congrInst2 φ (odd_power_product _ _ _ _ _ _ pos hF) (.eqRefl _)).eqTrans (odd.allOpen.wk.impE hi)

#print axioms map_action_zero
#print axioms map_action_scale_zero
#print axioms odd_power_product
#print axioms map_odd_shifted_power

end LeanProofs.IPRA.Algebra.FiniteSeries
