import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstCell

/-! Evaluate a product of determinants of arbitrary variable labels at
one vector. On a slot filling, the column lookup reads the original
site and row record at that index. -/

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

def columnValue (w P : PTm n) :=
  scalarDet (evaluation w (fstT P) (sndT P)) (sndT P)
ipra_subst columnValue

def evaluateBody : PTm 2 :=
  columnValue (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def fillingValue (w F r : PTm n) :=
  qprod evaluateBody r (pairT w F)
ipra_subst fillingValue

theorem evaluate_at (w F j : PTm n) :
    Γ ⊢[PRAAx] inst2 evaluateBody j (pairT w F) ≐ columnValue w (entry F j) := by
  ipra_eval [evaluateBody,subst_columnValue,subst_entry]

theorem evaluate_slot (w N S V r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] inst2 evaluateBody j (pairT w (slotFilling N S V r)) ≐
      scalarDet (evaluation w (slotMatrix N (entry S j) (entry V j)) (sndT (entry V j)))
        (sndT (entry V j)) := by
  refine (evaluate_at _ _ _).eqTrans ?_
  unfold columnValue
  have h := slot_column N S V r j hj
  ipra_congr! with [h.sndE] using [subst_scalarDet]
  ipra_congr! with [h.fstE,h.sndE] using [subst_evaluation]

#print axioms evaluate_at
#print axioms evaluate_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
