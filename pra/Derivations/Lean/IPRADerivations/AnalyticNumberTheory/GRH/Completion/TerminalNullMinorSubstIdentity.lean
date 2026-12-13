import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstSubstitution

/-! Value form of the polynomial identity in jet_columnDetProd_subst.
One assignment works for all columns, even when several columns
share a slot address. There are no determinant unit assumptions. -/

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

theorem column_det_product_subst (X Y G C m Q N S V r : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) :
    Γ ⊢[PRAAx] fillingValue (assignment X Y G C m Q N) (slotFilling N S V r) r ≐
      qmul (factorProduct G C S V r) (minorProd X Y m S V r) := by
  let x := actionData X Y G C m S V
  refine Prf.eqTrans ?_ ((product_multiply factorBody minorProductBody r x).eqTrans
    (qmul_congr (factor_product _ _ _ _ _ _ _ _) (minor_product _ _ _ _ _ _ _ _)))
  unfold x
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [layout] using [subst_slotLayout,subst_slotFilling,subst_pairT,
    subst_actionData,subst_assignment]
  rw [← GaussianRationalProductAlgebra.multiply_body_at]
  exact substituted_column _ _ _ _ _ _ _ _ _ _ _ layout hj

#print axioms column_det_product_subst

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
