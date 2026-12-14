import IPRADerivations.Algebra.FiniteSeries.TaylorEvaluation
import IPRADerivations.Algebra.FiniteSeries.GradedProduct
import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum
import IPRADerivations.Algebra.FiniteSeries.FactorActions
import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.Algebra.FiniteSeries.PowerComposition

/-! # Multiplicativity of finite Taylor evaluation

The terms of total order i have a common factor Z^i. If Z vanishes
below a and N ≤ a (d+1), the first d+1 diagonals suffice to compute
the product through jet length N.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem taylor_graded (f : PTm 2) (q F R S N d Z x a : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) :
    Γ ⊢[PRAAx] gradedThrough (taylorBody f) q F N (taylorData q F R S N Z x) a d := by
  unfold gradedThrough
  ipra_enter [_hi] with [low] using [subst_taylorData,subst_jetVanish]
  ipra_rw [taylor_body_at] using [subst_jetVanish]
  exact jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ low)

/-- One diagonal of the Taylor product, independent of the vanishing order. -/
theorem taylor_product_row (f g : PTm 2) (q F R S N Z x y i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAct q F R S N (cauchy f g q F R S x y i) (jetPower q F R S N Z i) ≐
      jetCauchy (taylorBody f) (taylorBody g) q F R S N
        (taylorData q F R S N Z x) (taylorData q F R S N Z y) i := by
  unfold cauchy jetCauchy
  refine jet_act_coeff_sum _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hj] with [hq,hF,hR] using
    [subst_crossData,subst_jetCrossData,subst_taylorData,subst_jetPower,pw]
  refine (jet_act_congr _ _ _ _ _ (cross_at f g _ _ _ _ _ _ _ _)
    (jet_power_congr _ _ _ _ _ (.eqRefl _) (eq_add_of_le (Common.le_of_lt_succ hj)))).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_power_add _ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (jet_factor_action _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact ((jet_cross_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (jet_mul_congr _ _ _ _ _
    (taylor_body_at f _ _ _ _ _ _ _ _) (taylor_body_at g _ _ _ _ _ _ _ _))).eqSymm

theorem taylor_product (f g : PTm 2) (q F R S N d Z x y a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    Γ ⊢[PRAAx] jetMul q F R S N (taylorAt f q F R S N (succ d) Z x)
      (taylorAt g q F R S N (succ d) Z y) ≐
        taylorAt (productBody f g) q F R S N (succ d) Z (productData q F R S x y) := by
  have pos := le_trans Common.one_le_two hq
  refine .eqSymm (Prf.eqTrans ?_ (jet_triangle_product _ _ _ _ _ _ _ _ _ _ _ pos hF cut
    (taylor_graded f _ _ _ _ _ _ _ _ _ low) (taylor_graded g _ _ _ _ _ _ _ _ _ low)))
  unfold taylorAt
  refine jet_triangle_sum _ _ _ _ _ _ _ _ _ _ _ _ pos ?_
  unfold jetRowsThrough
  ipra_enter [_hi] with [hq,hF,hR] using [subst_taylorData,subst_productData,pw]
  refine (taylor_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ (product_at f g _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (taylor_product_row _ _ _ _ _ _ _ _ _ _ _ hq hF hR)

#print axioms taylor_graded
#print axioms taylor_product_row
#print axioms taylor_product

end LeanProofs.IPRA.Algebra.FiniteSeries
