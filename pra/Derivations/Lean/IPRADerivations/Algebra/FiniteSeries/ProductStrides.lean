import IPRADerivations.Algebra.FiniteSeries.ProductSplit
import IPRADerivations.Algebra.FiniteSeries.SumStrides
import IPRADerivations.Algebra.FiniteSeries.CommonPower

/-! # Regroup a product by the remainder of the index

Extending the rectangle by a row multiplies each column by one
new factor. This also covers empty rows and columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def strideProductBody (f : PTm 2) : PTm 2 :=
  let a := fstT (fstT (fstT (var 1)))
  let b := sndT (fstT (fstT (var 1)))
  let c := sndT (fstT (var 1))
  jetProduct (strideCell f) (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (pairT (var 0) (sndT (var 1)))

def strideProductData (q F R S N w m x : PTm n) :=
  pairT (productData q F R S N m) (pairT w x)
omit [Coefficients] in
ipra_subst strideProductData [subst_productData]

theorem stride_product_at (f : PTm 2) (q F R S N w m x c : PTm n) :
    Γ ⊢[PRAAx] inst2 (strideProductBody f) c (strideProductData q F R S N w m x) ≐
      jetProduct (strideCell f) q F R S N m (pairT c (pairT w x)) := by
  ipra_eval [strideProductBody,strideProductData,productData,subst_jetProduct]

theorem jet_product_strides (f : PTm 2) (q F R S N w m x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetProduct f q F R S N (w*m) x ≐
      jetProduct (strideProductBody f) q F R S N w (strideProductData q F R S N w m x) := by
  ipra_induct m using [subst_jetProduct,subst_strideProductData]
  · refine (jet_product_length _ _ _ _ _ _ _ (mul_zero _)).eqTrans
      ((jet_product_zero _ _ _ _ _ _ _).eqTrans (Prf.eqSymm ?_))
    refine Prf.eqTrans ?_ ((jet_product_constant q F R S N w _).eqTrans (jet_unit_power _ _ _ _ _ _ hq hF hR))
    refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [_hc] using [subst_strideProductData,subst_jetUnit]
    exact (stride_product_at _ _ _ _ _ _ _ _ _ _).eqTrans (jet_product_zero _ _ _ _ _ _ _)
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetProduct,subst_strideProductData]
    refine (jet_product_length _ _ _ _ _ _ _ (mul_succ _ _)).eqTrans ?_
    refine (jet_product_split _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    refine (jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans (Prf.eqSymm ?_)
    refine jet_product_mul _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
    ipra_enter [_hc] using [subst_strideProductData]
    refine (stride_product_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (jet_product_succ _ _ _ _ _ _ _ _).eqTrans ?_
    exact jet_mul_congr _ _ _ _ _ (stride_product_at _ _ _ _ _ _ _ _ _ _).eqSymm
      ((stride_cell_at _ _ _ _ _).eqTrans (inst2_offB_pair _ _ _ _).eqSymm)

#print axioms stride_product_at
#print axioms jet_product_strides

end LeanProofs.IPRA.Algebra.FiniteSeries
