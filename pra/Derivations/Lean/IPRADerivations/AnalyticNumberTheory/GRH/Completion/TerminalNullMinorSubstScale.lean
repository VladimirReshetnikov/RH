import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianLabelEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstKey

/-! Apply column scaling to the transpose to extract the factors
on the selected rows, then separate the determinant of G. -/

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

def scalesRows (A B C V : PTm n) :=
  let h := sndT V
  weightedColumns weightBody (transpose A h h) (transpose B h h) h (pairT C V)
ipra_subst scalesRows [GaussianScalarDeterminantColumnScaling.subst_weightedColumns]

theorem scale_determinant (A B C V : PTm n)
    (h : Γ ⊢[PRAAx] scalesRows A B C V) :
    Γ ⊢[PRAAx] scalarDet B (sndT V) ≐
      qmul (weightProduct C V) (scalarDet A (sndT V)) := by
  refine (scalar_det_transpose _ _).eqSymm.eqTrans ?_
  exact (determinant_scale_columns _ _ _ _ _ h).eqTrans
    (qmul_congr (.eqRefl _) (scalar_det_transpose _ _))

theorem change_determinant (A B G C V : PTm n)
    (h : Γ ⊢[PRAAx] scalesRows (matrixProduct A (transpose G (sndT V) (sndT V)) (sndT V)) B C V) :
    Γ ⊢[PRAAx] scalarDet B (sndT V) ≐
      qmul (qmul (scalarDet G (sndT V)) (weightProduct C V)) (scalarDet A (sndT V)) := by
  refine (scale_determinant _ _ _ _ h).eqTrans ?_
  refine (qmul_congr (.eqRefl _) (scalar_det_multiply _ _ _)).eqTrans ?_
  refine (qmul_congr (.eqRefl _) ((qmul_commutative _ _).eqTrans
    (qmul_congr (scalar_det_transpose _ _) (.eqRefl _)))).eqTrans ?_
  exact (qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (qmul_commutative _ _) (.eqRefl _))

#print axioms scale_determinant
#print axioms change_determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
