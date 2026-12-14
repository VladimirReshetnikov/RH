import IPRADerivations.Algebra.DividedPowers.CurveEquations
import IPRADerivations.Algebra.DividedPowers.ProductRule
import IPRADerivations.Algebra.DividedPowers.ProductLinear

/-! # Multiplying the two differential equations by an arbitrary table

The right sides use the same table H at every earlier row. The
binomial weights therefore stay unchanged when the recurrence for
each derivative is inserted into the product. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_x_product (g : PTm 2) (q F R S a b N H W m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] binomialConvolution (derivative readX) g q F R S H W m ≐
      coeffAdd q F (coeffScale q F two (binomialConvolution readY g q F R S H W m))
        (coeffMul q F R S a (binomialConvolution readX g q F R S H W m)) := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqTrans ?_ (sum_congr _ _ (product_scale _ _ _ _ _ _ _ _ _ _ pos)
    (product_action _ _ _ _ _ _ _ _ _ _ hq hF hR))
  refine binomial_add _ _ _ _ _ _ _ _ _ _ _ _ _ pos ?_
  ipra_enter [hi] with [eqs,hm] using [subst_curveEquations,subst_linearData,subst_productData]
  have row := curve_equations_at eqs (lt_of_le_of_lt (Common.le_of_lt_succ hi) hm)
  refine (derivative_at _ _ _).eqTrans ((readX_row row).eqTrans ?_)
  exact sum_congr _ _ (scale_reader_at _ _ _ _ _ _).eqSymm (multiply_reader_at _ _ _ _ _ _ _ _).eqSymm

theorem curve_y_product (g : PTm 2) (q F R S a b N H W m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) (hm : Γ ⊢[PRAAx] lt m N) :
    let U := coeffUnit q F R S
    let sq := binomialConvolution (binomialProductBody readX readX) g q F R S (productData q F R S H H) W m
    Γ ⊢[PRAAx] binomialConvolution (derivative readY) g q F R S H W m ≐
      coeffAdd q F (coeffAdd q F (coeffMul q F R S U (inst2 g m W)) (coeffScale q F (succ two) sq))
        (coeffScale q F (pred q) (coeffMul q F R S a (binomialConvolution readY g q F R S H W m))) := by
  intro U sq
  have pos := le_trans Common.one_le_two hq
  let xx := binomialProductBody readX readX
  let s := linearData q F (succ two) (productData q F R S H H)
  have sum := product_add constantBody (scaleReader xx) g q F R S (constantData q F U) s W m pos
  have left := sum.eqTrans (sum_congr _ _ (binomial_constant _ _ _ _ _ _ _ _ pos)
    (product_scale _ _ _ _ _ _ _ _ _ _ pos))
  have right := (product_scale (multiplyReader readY) g q F R S (pred q) (productData q F R S a H) W m pos).eqTrans
    (scalar_right_congr _ _ _ (product_action _ _ _ _ _ _ _ _ _ _ hq hF hR))
  refine Prf.eqTrans ?_ (sum_congr _ _ left right)
  refine binomial_add _ _ _ _ _ _ _ _ _ _ _ _ _ pos ?_
  unfold s U
  ipra_enter [hi] with [eqs,hm] using [subst_curveEquations,subst_linearData,subst_productData,
    subst_constantData,subst_coeffUnit]
  have row := curve_equations_at eqs (lt_of_le_of_lt (Common.le_of_lt_succ hi) hm)
  refine (derivative_at _ _ _).eqTrans ((readY_row row).eqTrans ?_)
  refine sum_congr _ _ (Prf.eqTrans ?_ (add_reader_at _ _ _ _ _ _ _).eqSymm)
    (Prf.eqTrans ?_ (scale_reader_at _ _ _ _ _ _).eqSymm)
  · refine sum_congr _ _ (.eqRefl _) (Prf.eqTrans ?_ (scale_reader_at _ _ _ _ _ _).eqSymm)
    exact scalar_right_congr _ _ _ (binomial_product_at _ _ _ _ _ _ _ _ _).eqSymm
  · exact scalar_right_congr _ _ _ (multiply_reader_at _ _ _ _ _ _ _ _).eqSymm

#print axioms curve_x_product
#print axioms curve_y_product

end LeanProofs.IPRA.Algebra.DividedPowers
