import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstFactors

/-! The determinant charges are independent of X and Y. The product
of the original minors is independent of G and the charges. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalarData subst_scalarData
  scalar_body_at productBody productData subst_productData product_body_at matrixProduct
  subst_matrixProduct product_lookup)
open GaussianRationalFiniteSum (sum_congr_bounded multiply_body_at sum_multiply)
open GaussianRationalFubini (row column rowFirst columnFirst row_entry column_entry
  row_sum_at column_sum_at fubini)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianRationalFiniteProduct (qprod subst_qprod)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)
open TerminalFillingKronecker (labelRange subst_labelRange)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalProductAlgebra (product_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorProduct (G C S V r : PTm n) :=
  qprod factorBody r (actionData zero zero G C zero S V)
ipra_subst factorProduct

def minorProd (X Y m S V r : PTm n) :=
  qprod minorProductBody r (actionData X Y zero zero m S V)
ipra_subst minorProd

theorem factor_product (X Y G C m S V r : PTm n) :
    Γ ⊢[PRAAx] qprod factorBody r (actionData X Y G C m S V) ≐
      factorProduct G C S V r := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_actionData]
  exact (factor_body_at _ _ _ _ _ _ _ _).eqTrans (factor_body_at _ _ _ _ _ _ _ _).eqSymm

theorem minor_product (X Y G C m S V r : PTm n) :
    Γ ⊢[PRAAx] qprod minorProductBody r (actionData X Y G C m S V) ≐
      minorProd X Y m S V r := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_actionData]
  exact (minor_product_at _ _ _ _ _ _ _ _).eqTrans (minor_product_at _ _ _ _ _ _ _ _).eqSymm

#print axioms factor_product
#print axioms minor_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
