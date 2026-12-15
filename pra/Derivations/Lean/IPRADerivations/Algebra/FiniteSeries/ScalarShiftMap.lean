import IPRADerivations.Algebra.FiniteSeries.ScalarShift
import IPRADerivations.Algebra.FiniteSeries.ShiftedOdd
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits

/-! # Projecting powers of Y² + δ

An additive, scalar-linear map may be read on the binomial expansion.
Its values on the even powers determine the translated powers.
Vanishing on odd powers gives vanishing after multiplication by Y. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_square_power_one (q F R S Y δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let X := translatedSquare q F R S Y δ
    Γ ⊢[PRAAx] coeffPower q F R S X one ≐ X := by
  intro X
  refine (coeff_power_succ q F R S X zero).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl X)).eqTrans ?_
  unfold X translatedSquare
  refine (mul_add_vec _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  exact sum_congr _ _ (coeff_power_unit _ _ _ _ _ _ hq hF hR) (scalar_unit_fixed _ _ _ _ _ hq hF hR)

theorem map_translated_square_power (φ : PTm 2) (q F R S J r s U Y δ y m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hJ : Γ ⊢[PRAAx] le one J)
    (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (add : Γ ⊢[PRAAx] coeffAdditive φ q J F y)
    (scale : Γ ⊢[PRAAx] homNatScale φ q J q F y)
    (even : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 φ (coeffPower (Syn.shift q) (Syn.shift J) (Syn.shift r) (Syn.shift s)
        (Syn.shift Y) (two * var 0)) (Syn.shift y) ≐
      coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift U) (var 0))) :
    Γ ⊢[PRAAx] inst2 φ (coeffPower q J r s (translatedSquare q J r s Y δ) m) y ≐
      coeffPower q F R S (coeffAdd q F U (coeffScalar q F R S δ)) m := by
  refine (congrInst2 φ (binomial _ _ _ _ _ _ _ hq hJ hr) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (binomial _ _ _ _ _ _ _ hq hF hR).eqSymm)
  refine map_additive_sum φ rowBody rowBody _ _ _ _ _ _ _ add ?_
  ipra_enter [hi] with [hq,hF,hR,hJ,hr,scale]
    using [subst_rowData,subst_coeffPower,subst_coeffScalar,subst_homNatScale,pw]
  refine (congrInst2 φ ((row_body_at _ _ _ _ _ _ _ _).eqTrans
    (translated_cell _ _ _ _ _ _ _ _ hq hJ hr)) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ ((row_body_at _ _ _ _ _ _ _ _).eqTrans
    (cell_with_scalar _ _ _ _ _ _ _ _ hq hF hR)).eqSymm
  exact (coeff_map_scale φ _ _ _ _ _ _ _ _ (hom_nat_scale_at φ _ _ _ _ _ _ scale)).eqTrans
    (scalar_right_congr _ _ _ (even.allOpen.wk.impE hi))

theorem map_odd_translated_power (φ : PTm 2) (q F R S J x Y δ m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (add : Γ ⊢[PRAAx] coeffAdditive φ q F J x)
    (scale : Γ ⊢[PRAAx] homNatScale φ q F q J x)
    (odd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 φ (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift Y) (two * var 0 + one)) (Syn.shift x) ≐
      coeffZero (Syn.shift q) (Syn.shift J))) :
    Γ ⊢[PRAAx] inst2 φ (coeffMul q F R S Y (coeffPower q F R S (translatedSquare q F R S Y δ) m)) x ≐
      coeffZero q J := by
  have pos := le_trans Common.one_le_two hq
  refine (congrInst2 φ (mul_pair_congr _ _ _ _ (.eqRefl _)
    (binomial _ _ _ _ _ _ _ hq hF hR)) (.eqRefl _)).eqTrans ?_
  refine map_action_zero φ rowBody _ _ _ _ _ _ _ _ _ pos add ?_
  ipra_enter [hi] with [hq,pos,hF,hR,scale]
    using [subst_rowData,subst_coeffPower,subst_coeffScalar,subst_homNatScale,pw]
  refine (congrInst2 φ (mul_pair_congr _ _ _ _ (.eqRefl _)
    ((row_body_at _ _ _ _ _ _ _ _).eqTrans (translated_cell _ _ _ _ _ _ _ _ hq hF hR))) (.eqRefl _)).eqTrans ?_
  refine map_action_scale_zero _ _ _ _ _ _ _ _ _ _ pos hF scale ?_
  exact (congrInst2 φ (odd_power_product _ _ _ _ _ _ pos hF) (.eqRefl _)).eqTrans (odd.allOpen.wk.impE hi)

#print axioms translated_square_power_one
#print axioms map_translated_square_power
#print axioms map_odd_translated_power

end LeanProofs.IPRA.Algebra.FiniteSeries
