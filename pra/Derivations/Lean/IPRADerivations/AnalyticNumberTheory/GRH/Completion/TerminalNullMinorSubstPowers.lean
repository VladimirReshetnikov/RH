import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct

/-! The vector of Kronecker powers evaluates an arbitrary label
matrix in the same way as the polynomial minor specialization. -/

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

def powersBody : PTm 2 :=
  GaussianRationalReciprocal.power (sndT (var 1)) (pw (fstT (var 1)) (var 0))

def powerVector (b z U : PTm n) :=
  sequence powersBody U (pairT b z)
ipra_subst powerVector

theorem power_vector_at (b z U i : PTm n) (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] entry (powerVector b z U) i ≐ GaussianRationalReciprocal.power z (pw b i) := by
  refine (sequence_decode powersBody hi).eqTrans ?_
  ipra_eval [powersBody,GaussianRationalReciprocal.subst_power,pw,subst_ap2]

theorem power_cell (E b h z U i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (hj : Γ ⊢[PRAAx] lt j h) (range : Γ ⊢[PRAAx] lt (cell E i j) U) :
    Γ ⊢[PRAAx] cell (evaluation (powerVector b z U) E h) i j ≐ cell (scalarTable E b h z) i j :=
  (evaluation_at _ _ _ _ _ hi hj).eqTrans
    ((power_vector_at _ _ _ _ range).eqTrans (scalar_at E b h z i j hi hj).eqSymm)

#print axioms power_vector_at
#print axioms power_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
