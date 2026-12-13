import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstPowers

/-! Identify the shared assignment semantics with the original
filling polynomial at a vector of Kronecker powers. The slot layout
supplies the required label bounds for the direction filling. -/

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
open GaussianScalarDeterminant (scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalValueEquality (value_equal_of_code)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable scalar_at)
open TerminalFillingPolynomialProduct (fillingPolynomial filling_polynomial_value scalar_column_at)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange columns_label_range_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_column (F b r z U j : PTm n)
    (bounds : Γ ⊢[PRAAx] columnsLabelRange F r U) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] columnValue (powerVector b z U) (entry F j) ≐
      inst2 TerminalFillingPolynomialProduct.scalarBody j (pairT F (pairT b z)) := by
  refine Prf.eqTrans ?_ (scalar_column_at F b j z).eqSymm
  unfold columnValue
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [ha,hk] with [bounds,hj] using [subst_columnsLabelRange,subst_entry,
    subst_evaluation,subst_powerVector,subst_scalarTable]
  exact value_equal_of_code (power_cell _ _ _ _ _ _ _ ha hk
    (columns_label_range_at _ _ _ _ _ _ bounds hj ha hk))

theorem power_specialization (F b r z U : PTm n)
    (bounds : Γ ⊢[PRAAx] columnsLabelRange F r U) :
    Γ ⊢[PRAAx] fillingValue (powerVector b z U) F r ≐
      GaussianRationalHorner.evaluate (fillingPolynomial F b r) z := by
  refine Prf.eqTrans ?_ (filling_polynomial_value F b r z).eqSymm
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [bounds] using [subst_columnsLabelRange,subst_powerVector,subst_pairT]
  exact (evaluate_at _ _ _).eqTrans (power_column _ _ _ _ _ _ bounds hj)

theorem slot_power_specialization (Q N S V r b z : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) :
    Γ ⊢[PRAAx] fillingValue (powerVector b z (slotCount Q N)) (slotFilling N S V r) r ≐
      GaussianRationalHorner.evaluate (fillingPolynomial (slotFilling N S V r) b r) z :=
  power_specialization _ _ _ _ _ (slot_labels Q N S V r layout)

#print axioms power_column
#print axioms power_specialization
#print axioms slot_power_specialization

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
