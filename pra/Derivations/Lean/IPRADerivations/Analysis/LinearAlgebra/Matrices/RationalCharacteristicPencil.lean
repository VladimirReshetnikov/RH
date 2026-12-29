import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicTranslate

/-! # Rational evaluation of the characteristic determinant

At a rational argument t, the shifted Gaussian table agrees entrywise
with the embedding of tI − A. This identifies the polynomial value with
the embedding of the rational determinant, including in dimension zero. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCharacteristicPolynomial (polynomial polynomial_evaluation
  shiftedTable subst_shiftedTable shifted_lookup)
open GaussianRationalHorner (evaluate)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual scalar_det_congr)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_at matNeg subst_matNeg matNeg_at)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_add embed_negative)
open RationalMatrixScaling (scalarMat subst_scalarMat)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j : PTm n}

def pencilAt (A m t : PTm n) := matAdd (scalarMat t m) (matNeg A m m) m m

ipra_subst pencilAt [subst_matAdd,subst_scalarMat,subst_matNeg]

theorem pencilAt_entry (A t : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (shiftedTable (matrix A m m) m (embed t)) i j ≐
      cell (matrix (pencilAt A m t) m m) i j := by
  have hneg := (embed_congr (matNeg_at A m m i j hi hj)).eqTrans (embed_negative _)
  unfold pencilAt
  exact ipra_chain [shifted_lookup _ _ _ _ _ hi hj,
    qsub_congr (.eqRefl _) (matrix_lookup A m m i j hi hj),
    ← qadd_congr (embed_scalarMat_entry t hi hj) hneg,
    ← embed_add _ _,← embed_congr (matAdd_at _ _ _ _ _ _ hi hj),
    ← matrix_lookup _ _ _ _ _ hi hj]

theorem pencilAt_evaluation (A m t : PTm n) :
    Γ ⊢[PRAAx] evaluate (polynomial (matrix A m m) m) (embed t) ≐
      embed (determinant (pencilAt A m t) m) := by
  refine (polynomial_evaluation _ _ _).eqTrans ((scalar_det_congr _ _ _ ?_).eqTrans
    (determinant_embedding _ _).eqSymm)
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] using [subst_valueEqual,subst_cell,subst_shiftedTable,subst_matrix,
    subst_embed,subst_pencilAt]
  exact value_equal_of_code (pencilAt_entry _ _ hi hj)

#print axioms pencilAt_entry
#print axioms pencilAt_evaluation

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
