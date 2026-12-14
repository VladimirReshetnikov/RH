import IPRADerivations.Algebra.DividedPowers.CurveProducts
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction

/-! # The first integral of the translated differential equations

Differentiate y² + axy and x + x³ in divided powers. In the first
derivative the terms with y′ combine to x′y′. Inserting the other
equation then cancels the two copies of a x′y. The coefficient unit
is kept on the linear term, so the formula covers arbitrary codes. -/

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

def curveLeft (q F R S a H i : PTm n) :=
  coeffAdd q F (binomialConvolution readY readY q F R S H H i)
    (coeffMul q F R S a (binomialConvolution readX readY q F R S H H i))
omit [Coefficients] in
ipra_subst curveLeft [subst_coeffAdd,subst_coeffMul,subst_binomialConvolution]

def curveRight (q F R S H i : PTm n) :=
  let cube := binomialConvolution (binomialProductBody readX readX) readX q F R S
    (productData q F R S H H) H i
  coeffAdd q F (coeffMul q F R S (coeffUnit q F R S) (inst2 readX i H)) cube
omit [Coefficients] in
ipra_subst curveRight [subst_coeffAdd,subst_coeffMul,subst_coeffUnit,subst_inst2,
  subst_binomialConvolution,subst_productData]

theorem curve_left_succ (q F R S a b N H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) (hm : Γ ⊢[PRAAx] lt m N) :
    let dx := derivative readX
    let prod := fun f g => binomialConvolution f g q F R S H H m
    Γ ⊢[PRAAx] curveLeft q F R S a H (succ m) ≐
      coeffAdd q F (prod (derivative readY) dx) (coeffMul q F R S a (prod readY dx)) := by
  intro dx prod
  let dy := derivative readY
  have pos := le_trans Common.one_le_two hq
  have mixed := derivative_product readX readY q F R S H H m pos
  have square := (derivative_square readY q F R S H m pos hF).eqTrans
    (scalar_right_congr _ _ _ (binomial_comm _ _ _ _ _ _ _ _ _ pos hF))
  have step := curve_x_product dy q F R S a b N H H m hq hF hR eqs hm
  refine (sum_congr _ _ square (mul_pair_congr _ _ _ _ (.eqRefl _) mixed)).eqTrans ?_
  refine (sum_congr _ _ (.eqRefl _) ((mul_add_vec _ _ _ _ _ _ _ pos).eqTrans (add_comm_vec _ _ _ _))).eqTrans ?_
  refine (add_assoc_vec _ _ _ _ _ pos).eqSymm.eqTrans ?_
  exact sum_congr _ _ (step.eqSymm.eqTrans (binomial_comm _ _ _ _ _ _ _ _ _ pos hF))
    (mul_pair_congr _ _ _ _ (.eqRefl _) (binomial_comm _ _ _ _ _ _ _ _ _ pos hF))

variable [ModularCoefficients]

theorem curve_cubic_succ (q F R S a b N H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] curveLeft q F R S a H (succ m) ≐ curveRight q F R S H (succ m) := by
  let dx := derivative readX
  have pos := le_trans Common.one_le_two hq
  have step := curve_y_product dx q F R S a b N H H m hq hF hR eqs hm
  refine (curve_left_succ _ _ _ _ _ _ _ _ _ hq hF hR eqs hm).eqTrans ?_
  refine (coeff_add_of_sub _ _ _ _ _ pos (one_product _ _ _ _ _ _ pos) ?_ step).eqTrans ?_
  · refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ (one_product _ _ _ _ _ _ pos) ?_)
    refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
    ipra_rw [one_mul] using [subst_coeffScale]
  · exact sum_congr _ _ (mul_pair_congr _ _ _ _ (.eqRefl _) (derivative_at _ _ _))
      (derivative_cube _ _ _ _ _ _ _ hq hF hR).eqSymm

#print axioms curve_left_succ
#print axioms curve_cubic_succ

end LeanProofs.IPRA.Algebra.DividedPowers
