import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPolynomialMatrixColumn
import IPRADerivations.Analysis.Polynomials.Products.GaussianIntegralProduct

/-! # Scaling a polynomial matrix

Multiply every entry of a rectangular polynomial table by a common
polynomial. Each product buffer has the sum of the declared degrees.
Evaluation then gives ordinary scalar multiplication of the matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialMatrixColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianIntegralProduct (product_prefix_integral)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalPolynomialProduct (product subst_product product_length product_evaluation)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTranslation (evaluate_congr)
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral)
open SpreadCodedMatrixAlgebra (matScale subst_matScale matScale_at)
open SpreadMatrixTrace (same row)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B Y m k d L i j : PTm n}

private def scaleBody : PTm 3 :=
  let p := fstT (var 2)
  let sizes := sndT (var 2)
  product (fstT p) (cell (sndT p) (var 0) (var 1)) (fstT sizes) (sndT sizes)

def scale (B Y m k d L : PTm n) :=
  table scaleBody m k (pairT (pairT B Y) (pairT d L))

ipra_subst scale [subst_table]

theorem scale_at (B Y d L : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (scale B Y m k d L) i j ≐ product B (cell Y i j) d L := by
  ipra_table hi hj [scaleBody,subst_product,subst_cell]

/-- The product reads only the declared prefix of the scalar buffer. -/
theorem scale_integral_of_prefix (int : Γ ⊢[PRAAx] prefixIntegral B d)
    (h : Γ ⊢[PRAAx] integralTable Y m k L) :
    Γ ⊢[PRAAx] integralTable (scale B Y m k d L) m k (d+L) := by
  unfold integralTable integralRow
  ipra_enter [hi,hj] with [int,h] using [subst_prefixIntegral,subst_integralTable,subst_length,
    subst_cell,subst_scale]
  ipra_rw [scale_at _ _ _ _ hi hj] using [subst_prefixIntegral,subst_length]
  exact .andI (product_length _ _ _ _) (product_prefix_integral _ _ _ _ int
    (integralTable_at h hi hj).andE₂)

theorem scale_integral (_len : Γ ⊢[PRAAx] length B ≐ succ d) (int : Γ ⊢[PRAAx] prefixIntegral B d)
    (h : Γ ⊢[PRAAx] integralTable Y m k L) :
    Γ ⊢[PRAAx] integralTable (scale B Y m k d L) m k (d+L) :=
  scale_integral_of_prefix int h

theorem scale_value (z : PTm n) (len : Γ ⊢[PRAAx] length B ≐ succ d)
    (h : Γ ⊢[PRAAx] integralTable Y m k L) :
    Γ ⊢[PRAAx] same (evaluatedTable (scale B Y m k d L) m k z)
      (matScale (evaluate B z) (evaluatedTable Y m k z) m k) m k := by
  unfold same row
  ipra_enter [hi,hj] with [len,h] using [subst_integralTable,subst_length,subst_cell,subst_scale,
    subst_evaluatedTable,subst_matScale,subst_evaluate]
  exact ipra_chain [evaluated_lookup _ _ hi hj,evaluate_congr (scale_at _ _ _ _ hi hj) (.eqRefl _),
    product_evaluation _ _ _ _ _ len (integralTable_at h hi hj).andE₁,
    ← qmul_congr (.eqRefl _) (evaluated_lookup _ _ hi hj),← matScale_at _ _ _ _ _ _ hi hj]

#print axioms subst_scale
#print axioms scale_at
#print axioms scale_integral_of_prefix
#print axioms scale_integral
#print axioms scale_value

end LeanProofs.IPRA.Analysis.GaussianPolynomialMatrixColumn
