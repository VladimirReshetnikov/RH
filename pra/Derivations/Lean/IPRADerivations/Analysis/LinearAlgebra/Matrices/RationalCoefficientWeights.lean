import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoefficientRows
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedGraph

/-! # Testing a polynomial right change on a single rational matrix

The coefficient matrix stores every row of every degree. Integrality
of its scaled product with B is equivalent to the coefficient checks
on the changed table. There is no positivity assumption on the sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 19400

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra


open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail)
open RationalKroneckerProduct (lt_factor_right kron_quo_lt)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at integral_scale_at)
open RationalMatrixAlgebra
open RationalWeightedLocal (weighted subst_weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B p q h k r d i j : PTm n}

theorem weighted_of_coefficients
    (src : Γ ⊢[PRAAx] integralRect p (scaleMat q
      (matMul (coefficientRows A h k d) B (succ d*h) k r) (succ d*h) r) (succ d*h) r) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable A B h k r d) h zero r d := by
  unfold weightedTail weightedRow RationalWeightedLocal.coefficients
  ipra_enter [hi,hj,_low,hu] with [src] using [subst_integralRect,subst_scaleMat,subst_matMul,
    subst_coefficientRows,subst_weighted,subst_entry,subst_cell,subst_changeTable]
  exact RationalWeightedLocal.congr _ (.eqRefl _) (changed_coefficient _ _ _ hu hi hj)
    (integral_scale_at src (Order.mul_add_lt_mul hu hi) hj)

theorem coefficient_weight_at
    (src : Γ ⊢[PRAAx] weightedTail p q (changeTable A B h k r d) h zero r d)
    (hi : Γ ⊢[PRAAx] lt i (succ d*h)) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] weighted p q (cell (matMul (coefficientRows A h k d) B (succ d*h) k r) i j) := by
  have a := div_mod_at (x := i) (lt_factor_right hi)
  have pos := a.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have t := weighted_at src a.andE₂ hj (zero_le _)
  have s := RationalWeightedLocal.get _ _ _ _ _ t (kron_quo_lt hi)
  have eq := changed_coefficient A B k (kron_quo_lt hi) a.andE₂ hj
  exact RationalWeightedLocal.congr _ (.eqRefl _)
    ((cell_congr (.eqRefl _) pos (.eqRefl _)).eqTrans eq.eqSymm) s

theorem coefficients_of_weighted
    (src : Γ ⊢[PRAAx] weightedTail p q (changeTable A B h k r d) h zero r d) :
    Γ ⊢[PRAAx] integralRect p (scaleMat q
      (matMul (coefficientRows A h k d) B (succ d*h) k r) (succ d*h) r) (succ d*h) r := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [src] using [subst_weightedTail,subst_integral,subst_cell,
    subst_scaleMat,subst_matMul,subst_coefficientRows,subst_changeTable]
  exact RationalIntegralBuffers.transfer _ (scaleMat_at _ _ _ _ _ _ hi hj)
    (coefficient_weight_at src hi hj)

#print axioms weighted_of_coefficients
#print axioms coefficient_weight_at
#print axioms coefficients_of_weighted

end LeanProofs.IPRA.Analysis.RationalGraphColumns
