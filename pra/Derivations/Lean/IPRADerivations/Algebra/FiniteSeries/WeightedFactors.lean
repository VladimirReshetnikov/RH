import IPRADerivations.Algebra.FiniteSeries.WeightedProduct
import IPRADerivations.Algebra.FiniteSeries.ProductFactors

/-! # Distribute a product with natural multiplicities over paired factors -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_product_mul (h f g : PTm 2) (q F R S N m W z x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (split : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 h (var 0) (Syn.shift z) ≐
        jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
          (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] weightedProduct h q F R S N m W z ≐
      jetMul q F R S N (weightedProduct f q F R S N m W x) (weightedProduct g q F R S N m W y) := by
  unfold weightedProduct
  refine jet_product_mul _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_productData,pw]
  refine (weighted_power_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (jet_power_congr _ _ _ _ _ (split.allOpen.wk.impE hi) (.eqRefl _)).eqTrans ?_
  refine (jet_power_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (jet_mul_congr _ _ _ _ _ (weighted_power_at _ _ _ _ _ _ _ _ _)
    (weighted_power_at _ _ _ _ _ _ _ _ _)).eqSymm

#print axioms weighted_product_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
