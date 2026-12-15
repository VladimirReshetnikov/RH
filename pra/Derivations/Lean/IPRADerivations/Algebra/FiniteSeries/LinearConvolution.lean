import IPRADerivations.Algebra.FiniteSeries.LinearRetraction
import IPRADerivations.Algebra.FiniteSeries.MapActionSum

/-! # Descend the product of an arbitrary series with a base series

Only the right factor has to come from the base. The left factor can
be computed in the extension and returned after the multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open private map_entry from IPRADerivations.Algebra.FiniteSeries.JetMap

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_linear_mul (f j : PTm 2) (q F R S J r s x y N B A : PTm n)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y) :
    Γ ⊢[PRAAx] jetMap j N y (jetMul q J r s N B (jetMap f N x A)) ≐
      jetMul q F R S N (jetMap j N y B) A := by
  refine sequence_congr_bounded (jetMapBody j) (productBody jetEntry jetEntry) _ _ _ ?_
  ipra_enter [hm] with [lin] using [subst_coeffLinear,subst_jetMul,subst_productData,subst_jetMap]
  refine (jet_map_body j _ _ _).eqTrans (Prf.eqTrans ?_ (product_at _ _ _ _ _ _ _ _ _).eqSymm)
  refine (congrInst2 j (jet_mul_at _ _ _ _ _ _ _ _ hm) (.eqRefl _)).eqTrans ?_
  unfold cauchy
  refine map_additive_sum j _ _ _ _ _ _ _ _ _ (.andI lin.andE₁ lin.andE₂.andE₁) ?_
  ipra_enter [hi] with [lin,hm] using [subst_coeffLinear,subst_crossData,subst_jetMap]
  have left := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  refine (congrInst2 j (cross_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  refine (congrInst2 j (mul_pair_congr _ _ _ _ (.eqRefl _) (map_entry f _ _ _ _
    (lt_of_le_of_lt (Common.monus_le_self _ _) hm)).eqSymm)
    (.eqRefl _)).eqTrans ?_
  exact (coeff_linear_mul _ _ _ _ _ _ _ _ _ _ _ _ _ lin).eqTrans
    (mul_pair_congr _ _ _ _ (map_entry j _ _ _ _ left) (.eqRefl _))

#print axioms jet_linear_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
