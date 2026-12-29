import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicVariation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! # Translating the characteristic polynomial by a rational scalar

At every Gaussian rational z the two determinant tables for
χ_{A+aI}(z) and χ_A(z−a) have identical entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCharacteristicPolynomial (polynomial polynomial_evaluation
  shiftedTable subst_shiftedTable shifted_lookup)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual scalar_det_congr)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_at)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_equal embed_add embed_multiply)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat subst_scalarMat scaleMat_at scaleMat_eq_mul_left)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j : PTm n}

def translate (A a m : PTm n) := matAdd A (scalarMat a m) m m

ipra_subst translate [subst_matAdd,subst_scalarMat]

theorem embed_scalarMat_entry (a : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (scalarMat a m) i j) ≐ qmul (embed a) (delta i j) := by
  have h := matEq_trans (Γ := Γ) (scaleMat_eq_mul_left a (identityMat m) m m)
    (matMul_id_right _ _ _)
  exact ipra_chain [← embed_equal _ _ (matEq_at h hi hj),
    embed_congr (scaleMat_at _ _ _ _ _ _ hi hj),embed_multiply _ _,
    qmul_congr (.eqRefl _) (embed_identity_entry hi hj)]

theorem translate_entry (A a : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix (translate A a m) m m) i j ≐
      qadd (cell (matrix A m m) i j) (qmul (embed a) (delta i j)) := by
  unfold translate
  exact ipra_chain [matrix_lookup _ _ _ _ _ hi hj,embed_congr (matAdd_at _ _ _ _ _ _ hi hj),
    embed_add _ _,qadd_congr (matrix_lookup A m m i j hi hj).eqSymm (embed_scalarMat_entry a hi hj)]

private theorem shift_scalar (z a x e : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul z e) (qadd x (qmul a e)) ≐ qsub (qmul (qsub z a) e) x := by
  ipra_gauss_eq

theorem translate_shifted_entry (A a z : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (shiftedTable (matrix (translate A a m) m m) m z) i j ≐
      cell (shiftedTable (matrix A m m) m (qsub z (embed a))) i j := by
  refine (shifted_lookup _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (shifted_lookup _ _ _ _ _ hi hj).eqSymm)
  exact (qsub_congr (.eqRefl _) (translate_entry A a hi hj)).eqTrans (shift_scalar _ _ _ _)

theorem translate_evaluation (A a m z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polynomial (matrix (translate A a m) m m) m) z ≐
      evaluate (polynomial (matrix A m m) m) (qsub z (embed a)) := by
  refine (polynomial_evaluation _ _ _).eqTrans ((scalar_det_congr _ _ _ ?_).eqTrans
    (polynomial_evaluation _ _ _).eqSymm)
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] using [subst_valueEqual,subst_cell,subst_shiftedTable,subst_matrix,
    subst_translate,subst_qsub,subst_embed]
  exact value_equal_of_code (translate_shifted_entry _ _ _ hi hj)

#print axioms embed_scalarMat_entry
#print axioms translate_entry
#print axioms translate_shifted_entry
#print axioms translate_evaluation

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
