import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstScale

/-! Extract the determinant of G and all row charges from a single
column, even for zero height or repeated target rows. -/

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
open GaussianScalarDeterminantColumnScaling (weightedColumns determinant_scale_columns)
open private weightedRow from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_direction (X Y G C m Q N s V : PTm n)
    (hr : Γ ⊢[PRAAx] slotRecord Q N s V) :
    Γ ⊢[PRAAx] scalesRows (selectedProduct X Y G m s V)
      (directionMatrix X Y G C m Q N s V) (entry C s) V := by
  unfold scalesRows weightedColumns weightedRow
  ipra_enter [hk,hi] with [hr] using [subst_slotRecord,subst_directionMatrix,
    subst_selectedProduct,subst_transpose,subst_entry,subst_pairT]
  refine (transpose_lookup _ _ _ _ _ hk hi).eqTrans ?_
  exact (direction_cell _ _ _ _ _ _ _ _ _ _ _ hr hi hk).eqTrans
    (qmul_congr (.eqRefl _) (transpose_lookup _ _ _ _ _ hk hi).eqSymm)

theorem direction_determinant (X Y G C m Q N s V : PTm n)
    (hr : Γ ⊢[PRAAx] slotRecord Q N s V) :
    let h := sndT V
    Γ ⊢[PRAAx] scalarDet (directionMatrix X Y G C m Q N s V) h ≐
      qmul (qmul (scalarDet (cell G s h) h) (weightProduct (entry C s) V))
        (scalarDet (minorMatrix (entry X s) (entry Y s) m V) h) :=
  change_determinant _ _ _ _ _ (weighted_direction _ _ _ _ _ _ _ _ _ hr)

#print axioms weighted_direction
#print axioms direction_determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
