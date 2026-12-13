import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstKey

/-! Evaluate a matrix of variable labels at a shared vector of values.
The charge of a selected row is read at the height of its column. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evaluationBody : PTm 3 :=
  entry (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1))

def evaluation (w A h : PTm n) :=
  table evaluationBody h h (pairT w A)
ipra_subst evaluation

theorem evaluation_at (w A h i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] cell (evaluation w A h) i k ≐ entry w (cell A i k) := by
  refine (table_lookup evaluationBody _ _ _ _ _ hi hk).eqTrans ?_
  ipra_eval [evaluationBody,subst_entry,subst_cell]

def weightBody : PTm 2 :=
  cell (fstT (var 1)) (sndT (sndT (var 1))) (entry (fstT (sndT (var 1))) (var 0))

theorem weight_at (C V i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (pairT C V) ≐ cell C (sndT V) (entry (fstT V) i) := by
  ipra_eval [weightBody,subst_cell,subst_entry]

def weightProduct (C V : PTm n) := qprod weightBody (sndT V) (pairT C V)
ipra_subst weightProduct

#print axioms evaluation_at
#print axioms weight_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
