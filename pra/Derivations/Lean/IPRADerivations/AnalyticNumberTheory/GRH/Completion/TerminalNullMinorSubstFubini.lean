import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstKernel

/-! Factor the two orders of summation of one substituted entry.
The row order evaluates the changed directions first. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem direction_row (X Y T b k a h : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row directionTerm a h (minorData X Y T b k) ≐
      qmul (cell X b a) (scalarDot Y T h a k) := by
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_cell,subst_pairT,subst_minorData,subst_scalarData]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((direction_term_at _ _ _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

theorem direction_column (X Y T b k j m : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column directionTerm j m (minorData X Y T b k) ≐
      qmul (scalarDot X Y m b j) (cell T j k) := by
  refine Prf.eqTrans ?_ (qmul_commutative _ _)
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ha] using [subst_cell,subst_pairT,subst_minorData,subst_scalarData]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((direction_term_at _ _ _ _ _ _ _).eqTrans ?_)
  refine (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_commutative _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

#print axioms direction_row
#print axioms direction_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
