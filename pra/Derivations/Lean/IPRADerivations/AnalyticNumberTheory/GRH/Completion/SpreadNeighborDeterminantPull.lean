import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAdjugateDescent
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantConjugation

/-! Read the determinant of the marked trace pullback. All products
are the actual right maps, whose entries agree with the square table
products. For an integral map conjugation fixes its determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDeterminantPull

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMatrixFiniteSums (product_lookup subst_matrixProduct)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical scalar_det_congr)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianScalarDeterminantConjugation (determinant_conjugate)
open GaussianRationalConjugation (point point_congr subst_point)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadMatrixTrace (same subst_same read)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadNeighborTraceForm (pull)
open SpreadNeighborIntegral (integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y N : PTm n}

theorem congr (e : Γ ⊢[PRAAx] same X Y N N) :
    Γ ⊢[PRAAx] scalarDet X N ≐ scalarDet Y N := by
  apply scalar_det_congr
  ipra_enter [hi,hj] with [e] using [subst_same,subst_cell,subst_valueEqual]
  exact value_equal_of_code (read e hi hj)

theorem product (X Y N : PTm n) :
    Γ ⊢[PRAAx] scalarDet (rightMap X Y N N N) N ≐ qmul (scalarDet X N) (scalarDet Y N) := by
  refine Prf.eqTrans ?_ (scalar_det_multiply _ _ _)
  apply scalar_det_congr
  ipra_enter [hi,hj] using [subst_cell,subst_rightMap,subst_matrixProduct,subst_valueEqual]
  exact value_equal_of_code ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (product_lookup _ _ _ _ _ hi hj).eqSymm)

theorem star (X N : PTm n) :
    Γ ⊢[PRAAx] scalarDet (adjoint X N N) N ≐ point (scalarDet X N) := by
  refine Prf.eqTrans ?_ (point_congr (scalar_det_transpose X N))
  apply Prf.eqSymm
  apply determinant_conjugate
  ipra_enter [hi,hj] using [subst_cell,subst_adjoint,subst_transpose,subst_point]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans (point_congr (transpose_lookup _ _ _ _ _ hi hj)).eqSymm

theorem real (h : Γ ⊢[PRAAx] integral X N) :
    Γ ⊢[PRAAx] scalarDet (adjoint X N N) N ≐ scalarDet X N :=
  (star _ _).eqTrans ((SpreadNeighborTraceProducts.real
    (SpreadNeighborIntegralDeterminant.determinant h)).eqTrans (recode_eq _ (scalar_det_canonical _ _)))

theorem pullback (T : PTm n) (h : Γ ⊢[PRAAx] integral X N) :
    Γ ⊢[PRAAx] scalarDet (pull T X N) N ≐
      qmul (qmul (scalarDet X N) (scalarDet X N)) (scalarDet T N) :=
  (product _ _ _).eqTrans ((qmul_congr (real h) ((product _ _ _).eqTrans
    (qmul_commutative _ _))).eqTrans (qmul_associative _ _ _).eqSymm)

#print axioms pullback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDeterminantPull
