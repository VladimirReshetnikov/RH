import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstEvaluation

/-! For every column of the actual slot filling, substitution gives
the product of its charge factor and its original minor. -/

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

theorem substituted_column (X Y G C m Q N S V r j : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] inst2 evaluateBody j (pairT (assignment X Y G C m Q N) (slotFilling N S V r)) ≐
      inst2 (GaussianRationalProductAlgebra.multiplyBody factorBody minorProductBody)
        j (actionData X Y G C m S V) := by
  have hr : Γ ⊢[PRAAx] slotRecord Q N (entry S j) (entry V j) := by
    ipra_elim layout at j with [hj] using [slotLayout,subst_slotRecord,subst_entry]
  rw [GaussianRationalProductAlgebra.multiply_body_at]
  refine (evaluate_slot (assignment X Y G C m Q N) N S V r j hj).eqTrans ?_
  refine (direction_determinant X Y G C m Q N (entry S j) (entry V j) hr).eqTrans ?_
  exact qmul_congr (factor_body_at X Y G C m S V j).eqSymm
    (minor_product_at X Y G C m S V j).eqSymm

#print axioms substituted_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
