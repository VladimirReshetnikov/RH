import IPRADerivations.Algebra.DividedPowers.TableGradedProduct
import IPRADerivations.Algebra.DividedPowers.TablePower
import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum

/-! # Substitution from ordinary coefficients into divided powers preserves products

The polynomial coefficients combine by ordinary Cauchy products.
Their images are divided-power tables, so their product uses a
binomial convolution. Vanishing of Z to order a makes the omitted
diagonals invisible at every retained derivative order. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_factor_action (q F R S N X Y A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let act := jetAct q F R S N
    let mul := tableMul q F R S N
    Γ ⊢[PRAAx] act (coeffMul q F R S X Y) (mul A B) ≐ mul (act X A) (act Y B) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (table_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm
  refine jet_act_congr _ _ _ _ _ (.eqRefl _) ?_
  exact (jet_act_congr _ _ _ _ _ (.eqRefl _) (table_mul_comm _ _ _ _ _ _ _ pos hF)).eqTrans
    ((table_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (table_mul_comm _ _ _ _ _ _ _ pos hF))

theorem table_taylor_graded (q F R S N d Z A a : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) :
    Γ ⊢[PRAAx] gradedThrough tableTaylorBody q F N (taylorData q F R S N Z A) a d := by
  unfold gradedThrough
  ipra_enter [_hi] with [low] using [subst_taylorData,subst_jetVanish]
  ipra_rw [table_taylor_body] using [subst_jetVanish]
  exact jet_vanish_act _ _ _ _ _ _ _ _ (table_vanish_power _ _ _ _ _ _ _ _ low)

/-- Every product on the i-th diagonal contains the same power of Z. -/
theorem table_taylor_product_row (q F R S N Z A B i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAct q F R S N (cauchy jetEntry jetEntry q F R S A B i) (tablePower q F R S N Z i) ≐
      tableCauchy tableTaylorBody tableTaylorBody q F R S N
        (taylorData q F R S N Z A) (taylorData q F R S N Z B) i := by
  unfold cauchy tableCauchy
  refine jet_act_coeff_sum _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hj] with [hq,hF,hR] using
    [subst_crossData,subst_jetCrossData,subst_taylorData,subst_tablePower,pw]
  refine (jet_act_congr _ _ _ _ _ ((cross_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _)))
    (table_power_congr _ _ _ _ _ (.eqRefl _) (eq_add_of_le (Common.le_of_lt_succ hj)))).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (table_power_add _ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (table_factor_action _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact ((table_cross_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (table_mul_congr _ _ _ _ _
    (table_taylor_body _ _ _ _ _ _ _ _) (table_taylor_body _ _ _ _ _ _ _ _))).eqSymm

theorem eval_table_mul (q F R S d N Z A B a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    Γ ⊢[PRAAx] evalTable q F R S d N Z (jetMul q F R S (succ d) A B) ≐
      tableMul q F R S N (evalTable q F R S d N Z A) (evalTable q F R S d N Z B) := by
  have pos := le_trans Common.one_le_two hq
  unfold evalTable tableTaylor
  refine Prf.eqTrans ?_ (table_triangle_product _ _ _ _ _ _ _ _ _ _ _ pos hF cut
    (table_taylor_graded _ _ _ _ _ _ _ _ _ low) (table_taylor_graded _ _ _ _ _ _ _ _ _ low))
  refine table_triangle_sum _ _ _ _ _ _ _ _ _ _ _ _ pos hF ?_
  unfold tableRowsThrough
  ipra_enter [hi] with [hq,hF,hR] using [subst_taylorData,subst_jetMul,pw]
  refine (table_taylor_body _ _ _ _ _ _ _ _).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ (jet_mul_at _ _ _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans
    (table_taylor_product_row _ _ _ _ _ _ _ _ _ hq hF hR)

#print axioms table_factor_action
#print axioms table_taylor_graded
#print axioms table_taylor_product_row
#print axioms eval_table_mul

end LeanProofs.IPRA.Algebra.DividedPowers
