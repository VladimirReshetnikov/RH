import IPRADerivations.Algebra.FiniteSeries.ShiftedSquare
import IPRADerivations.Algebra.FiniteSeries.MapActionSum
import IPRADerivations.Algebra.FiniteSeries.DilationDescent

/-! # Transporting powers of a shifted square by an additive map

A scalar-linear map reading the even powers of Y as powers of U also
reads the powers of 1 + Y² as powers of 1 + U, up to the same bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.Binomial (binom)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_square_power_one (q F R S Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let X := shiftedSquare q F R S Y
    Γ ⊢[PRAAx] coeffPower q F R S X one ≐ X := by
  intro X
  refine (coeff_power_succ q F R S X zero).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl X)).eqTrans ?_
  unfold X shiftedSquare
  refine (mul_add_vec _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  exact sum_congr _ _ (coeff_power_unit _ _ _ _ _ _ hq hF hR) (unit_square _ _ _ _ hq hF hR)

theorem cell_with_unit (q F R S U m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] cell q F R S U (coeffUnit q F R S) m i ≐
      coeffScale q F (binom m i) (coeffPower q F R S U i) := by
  unfold cell powerPair
  refine scalar_right_congr _ _ _ ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_unit_power _ _ _ _ _ hq hF hR)).eqTrans ?_
  exact (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    (coeff_power_unit _ _ _ _ _ _ hq hF hR)

theorem map_shifted_square_power (φ : PTm 2) (q F R S J r s U Y y m : PTm n)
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
    Γ ⊢[PRAAx] inst2 φ (coeffPower q J r s (shiftedSquare q J r s Y) m) y ≐
      coeffPower q F R S (coeffAdd q F U (coeffUnit q F R S)) m := by
  refine (congrInst2 φ (binomial _ _ _ _ _ _ _ hq hJ hr) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (binomial _ _ _ _ _ _ _ hq hF hR).eqSymm)
  refine map_additive_sum φ rowBody rowBody _ _ _ _ _ _ _ add ?_
  ipra_enter [hi] with [hq,hF,hR,hJ,hr,scale]
    using [subst_rowData,subst_coeffPower,subst_coeffUnit,subst_homNatScale,pw]
  refine (congrInst2 φ ((row_body_at _ _ _ _ _ _ _ _).eqTrans
    (shifted_cell _ _ _ _ _ _ _ hq hJ hr)) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ ((row_body_at _ _ _ _ _ _ _ _).eqTrans
    (cell_with_unit _ _ _ _ _ _ _ hq hF hR)).eqSymm
  exact (coeff_map_scale φ _ _ _ _ _ _ _ _ (hom_nat_scale_at φ _ _ _ _ _ _ scale)).eqTrans
    (scalar_right_congr _ _ _ (even.allOpen.wk.impE hi))

#print axioms shifted_square_power_one
#print axioms cell_with_unit
#print axioms map_shifted_square_power

end LeanProofs.IPRA.Algebra.FiniteSeries
