import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicProductMatrixOrbit
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePolynomialProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication

/-!
# Multiplicativity for the actual monic product remainder

The controlled remainder of the original coefficient product has the
same specialized multiplication matrix as the product of the two
original multiplication matrices. Consequently its determinant is the
actual product norm at every scalar parameter.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicNormMultiplication

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData matrixProduct product_lookup subst_matrixProduct)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianTranslatedNonconstant (recode_congr)
open GaussianPolynomialMonicCompanion (values subst_values rowShape subst_rowShape row_shape_at)
open GaussianPolynomialMonicHornerReduction (remainder subst_remainder width subst_width)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot slot_range)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianMonicRemainderMatrix (remainder_matrix_orbit)
open GaussianMonicProductMatrixOrbit (sourceMatrix subst_sourceMatrix source_product_shifted_sum)
open GaussianMonicConvolutionOrbit (product_weighted_orbit)
open GaussianMonicShiftedOrbit (weighted_cell weighted_term_at subst_orbitTable subst_column)
open GaussianMonicCompanionAction (column)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem resize_shape (G m a : PTm n) (h : Γ ⊢[PRAAx] rowShape G m a)
    (d : Γ ⊢[PRAAx] succ (pred m) ≐ m) : Γ ⊢[PRAAx] rowShape G (succ (pred m)) a := by
  ipra_enter [hi] with [h, d] using [subst_rowShape]
  exact row_shape_at _ _ _ (var 0) h (lt_congr (.eqRefl _) d hi)

private theorem specialize_product_weight (G H m a b x k : PTm n)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hH : Γ ⊢[PRAAx] rowShape H m b)
    (hd : Γ ⊢[PRAAx] succ (pred m) ≐ m)
    (hk : Γ ⊢[PRAAx] lt k (succ (pred m+pred m))) : Γ ⊢[PRAAx]
    entry (values (GaussianBivariatePolynomialProduct.product G H (pred m) (pred m) a b)
        (succ (pred m+pred m)) x) k ≐
      entry (GaussianRationalPolynomialProduct.product (values G m x) (values H m x) (pred m) (pred m)) k := by
  have e := GaussianBivariatePolynomialProduct.specialized_lookup G H (pred m) (pred m) a b x k
    (resize_shape G m a hG hd) (resize_shape H m b hH hd) (Order.le_of_lt_succ hk)
  have q : Γ ⊢[PRAAx] GaussianRationalPolynomialProduct.product (values G (succ (pred m)) x)
      (values H (succ (pred m)) x) (pred m) (pred m) ≐
      GaussianRationalPolynomialProduct.product (values G m x) (values H m x) (pred m) (pred m) := by
    ipra_congr (GaussianRationalPolynomialProduct.product
      (values (var 0) (var 1) (var 2)) (values (var 3) (var 1) (var 2)) (var 4) (var 4) : PTm 5)
      with [.eqRefl G,hd,.eqRefl x,.eqRefl H,.eqRefl (pred m)]
  exact e.eqTrans (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr q (.eqRefl k))

/-- The literal controlled remainder of the actual bivariate product. -/
def productRemainder (F G H m a b c : PTm n) : PTm n :=
  remainder F (GaussianBivariatePolynomialProduct.product G H (pred m) (pred m) a b)
    m (a+b) c (pred m+pred m)

ipra_subst productRemainder [subst_remainder,GaussianBivariatePolynomialProduct.subst_product,
  PTm.subst_add,PTm.subst_pred]

/-- The literal matrix of the product remainder uses its original
computed coefficient width. -/
def productRemainderMatrix (F G H m a b c x : PTm n) : PTm n :=
  sourceMatrix F (productRemainder F G H m a b c) m (width (a+b) c (succ (pred m+pred m))) c x

ipra_subst productRemainderMatrix [subst_sourceMatrix,subst_productRemainder,subst_width,
  PTm.subst_add,PTm.subst_pred,ConciseIPRA.PTm.subst_succ]

theorem product_remainder_matrix_cell (F G H m a b c x r j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hH : Γ ⊢[PRAAx] rowShape H m b)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (productRemainderMatrix F G H m a b c x) r j ≐
      cell (matrixProduct (sourceMatrix F G m a c x) (sourceMatrix F H m b c x) m) r j := by
  let p := pred m
  let L := succ (p+p)
  let U := GaussianBivariatePolynomialProduct.product G H p p a b
  let W := GaussianRationalPolynomialProduct.product (values G m x) (values H m x) p p
  let D := GaussianMonicShiftedOrbit.orbitTable F m c x L j
  let r₀ := slot m r
  have hU : Γ ⊢[PRAAx] rowShape U L (a+b) :=
    (GaussianBivariatePolynomialProduct.product_stored G H p p a b).andE₂.andE₁
  have dot : Γ ⊢[PRAAx] scalarDot D (column (values U L x) L) L r₀ zero ≐
      scalarDot D (column W L) L r₀ zero := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hin] with [mm := hm, gg := hG, hh := hH, hr] using [p, L, U, W, D, r₀,
      subst_rowShape, subst_scalarData, subst_orbitTable, subst_column, subst_values, subst_slot,
      GaussianBivariatePolynomialProduct.subst_product, GaussianRationalPolynomialProduct.subst_product]
    have rr := slot_range _ _ hr
    exact (weighted_term_at _ _ _ _ _ _ _ _ (var 0) rr hin).eqTrans
      ((qmul_congr (.eqRefl _)
        (specialize_product_weight _ _ _ _ _ _ (var 0) gg hh (Common.pos_of_one_le mm).eqSymm hin)).eqTrans
        (weighted_term_at _ _ _ _ _ _ _ _ (var 0) rr hin).eqSymm)
  have middle := (weighted_cell F m c x L j (values U L x) r₀ (slot_range _ _ hr)).eqTrans
    (dot.eqTrans (weighted_cell F m c x L j W r₀ (slot_range _ _ hr)).eqSymm)
  exact (remainder_matrix_orbit F U m (a+b) c (p+p) x r j hm hF hU hr hj).eqTrans
    (middle.eqTrans ((product_weighted_orbit F m c x j r₀ (values G m x) (values H m x) p p
      (slot_range _ _ hr)).eqTrans ((source_product_shifted_sum F G H m a b c x r j hm hF hG hH hr hj).eqSymm.eqTrans
        (product_lookup _ _ _ _ _ hr hj).eqSymm)))

/-- Multiplicativity for the scalar determinant of the original
multiplication matrix, with the product formed by the existing
convolution and controlled monic remainder programs. -/
theorem product_remainder_norm (F G H m a b c x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hH : Γ ⊢[PRAAx] rowShape H m b) : Γ ⊢[PRAAx]
    scalarDet (productRemainderMatrix F G H m a b c x) m ≐
      qmul (scalarDet (sourceMatrix F G m a c x) m) (scalarDet (sourceMatrix F H m b c x) m) := by
  let A := sourceMatrix F G m a c x
  let B := sourceMatrix F H m b c x
  have agree : Γ ⊢[PRAAx] scalarCellsEqual (productRemainderMatrix F G H m a b c x) (matrixProduct A B m) m := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hr, hj] with [hm, hF, hG, hH] using [A, B, subst_rowShape, subst_cell,
      subst_productRemainderMatrix, subst_sourceMatrix, subst_matrixProduct]
    exact equal_values_of_recode_equal _ _ (recode_congr
      (product_remainder_matrix_cell _ _ _ _ _ _ _ _ (var 1) (var 0) hm hF hG hH hr hj))
  exact (scalar_det_congr _ _ _ agree).eqTrans (GaussianScalarDeterminantMultiplication.scalar_det_multiply A B m)

theorem actual_product_remainder_norm_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (le one (var 3) ⟶ rowShape (var 0) (var 3) (var 6) ⟶ rowShape (var 1) (var 3) (var 4) ⟶
      rowShape (var 2) (var 3) (var 5) ⟶
      scalarDet (productRemainderMatrix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)) (var 3) ≐
        qmul (scalarDet (sourceMatrix (var 0) (var 1) (var 3) (var 4) (var 6) (var 7)) (var 3))
          (scalarDet (sourceMatrix (var 0) (var 2) (var 3) (var 5) (var 6) (var 7)) (var 3))) :=
  closeUniv 8 (.impI (.impI (.impI (.impI
    (product_remainder_norm _ _ _ _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianMonicNormMultiplication
