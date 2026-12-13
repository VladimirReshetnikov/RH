import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstFubini

/-! Interchange the direction and source sums. This identifies every
changed minor with the original minor multiplied by G transposed. -/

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

theorem direction_apply (X Y G m h b k : PTm n) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] scalarDot X (newDirections Y G m h) m b k ≐
      rowFirst directionTerm m h (minorData X Y (transpose G h h) b k) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] with [hk] using [subst_pairT,subst_minorData,subst_scalarData,
    subst_newDirections,subst_transpose]
  rw [← GaussianRationalFubini.row_sum_body_at]
  refine (scalar_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_sum_at _ _ _ _).eqSymm)
  exact (qmul_congr (.eqRefl _) (new_direction_at _ _ _ _ _ _ ha hk)).eqTrans
    (direction_row _ _ _ _ _ _ _).eqSymm

theorem direction_multiply (X Y T m V i k : PTm n) (hi : Γ ⊢[PRAAx] lt i (sndT V))
    (hk : Γ ⊢[PRAAx] lt k (sndT V)) :
    Γ ⊢[PRAAx] columnFirst directionTerm m (sndT V) (minorData X Y T (entry (fstT V) i) k) ≐
      cell (matrixProduct (minorMatrix X Y m V) T (sndT V)) i k := by
  refine Prf.eqTrans ?_ (product_lookup _ _ _ _ _ hi hk).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hi] using [subst_pairT,subst_minorData,subst_scalarData,
    subst_minorMatrix,subst_entry]
  rw [← GaussianRationalFubini.column_sum_body_at]
  refine (column_sum_at _ _ _ _).eqTrans ((direction_column _ _ _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (minor_cell _ _ _ _ _ _ hi hj).eqSymm (.eqRefl _)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm

theorem direction_product (X Y G m V i k : PTm n) (hi : Γ ⊢[PRAAx] lt i (sndT V))
    (hk : Γ ⊢[PRAAx] lt k (sndT V)) :
    let h := sndT V
    Γ ⊢[PRAAx] scalarDot X (newDirections Y G m h) m (entry (fstT V) i) k ≐
      cell (matrixProduct (minorMatrix X Y m V) (transpose G h h) h) i k :=
  (direction_apply _ _ _ _ _ _ _ hk).eqTrans
    ((GaussianRationalFubini.fubini _ _ _ _).eqTrans (direction_multiply _ _ _ _ _ _ _ hi hk))

#print axioms direction_apply
#print axioms direction_multiply
#print axioms direction_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
