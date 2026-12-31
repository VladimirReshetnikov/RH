import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiagonalOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScaledGramOrder
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # Diagonal forms obtained by rounding square roots

Replace each positive integer weight by the square of its integer
square root. The resulting quadratic form lies between a quarter
of the original form and the original form. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalGramDiagonal

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE_congr subst_rationalEq subst_rationalLE)
open RationalDeterminantOrder (diagLe loewner_of_diagonal scale_diagonal)
open RationalDivision (multiply_eq_zero_left rationalEq_of_eq)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at)
open RationalLocalSmith (isDiagMat isDiagMat_at isDiagMat_diagMat subst_isDiagMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMatrixTranspose (transpose_diagMat)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalSignedInteger (natCode subst_natCode natCode_multiply natCode_order)
open RationalSmithCut (diagonal_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i x z D : PTm n}

theorem four_sq_isqrt (h : Γ ⊢[PRAAx] le one z) :
    Γ ⊢[PRAAx] le z (num 4 * (isqrt z * isqrt z)) := by
  have pos : Γ ⊢[PRAAx] le one (isqrt z) :=
    Isqrt.le_of_sq_le (le_congr (one_mul one).eqSymm (.eqRefl _) h)
  have b : Γ ⊢[PRAAx] le (isqrt z + one) (two * isqrt z) := by ipra_le! with [pos]
  exact le_trans (le_of_lt (lt_isqrt_succ_sq z))
    (le_congr (.eqRefl _) (by ipra_ring) (sq_le_sq b))

theorem metric_cell (w : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (metric w m x) i i ≐ natCode (inst2 w i x) :=
  (diagMat_diag m (weightList w m x) i i hi hi (.eqRefl _)).eqTrans (weight_read w m x i hi)

theorem metric_diagonal (w : PTm 2) (m x : PTm n) : Γ ⊢[PRAAx] isDiagMat (metric w m x) m :=
  isDiagMat_diagMat m (weightList w m x)

theorem diagonal_square (d : Γ ⊢[PRAAx] isDiagMat D m) :
    Γ ⊢[PRAAx] isDiagMat (matMul D D m m m) m := by
  unfold isDiagMat
  ipra_enter [hi,hj,ne] with [d] using [subst_isDiagMat,subst_matMul,subst_cell,
    subst_rationalEq,subst_scalarZero]
  exact rationalEq_of_eq ((diagonal_product _ d hi hj).eqTrans
    (multiply_eq_zero_left (isDiagMat_at d hi hj ne)))

theorem square_cell (w : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    let D := metric w m x
    Γ ⊢[PRAAx] cell (matMul D D m m m) i i ≐ natCode (inst2 w i x * inst2 w i x) := by
  intro D
  have e := metric_cell w x hi
  exact (diagonal_product D (metric_diagonal w m x) hi hi).eqTrans
    ((multiply_congr e e).eqTrans (natCode_multiply _ _))

theorem metric_square (w : PTm 2) (m x : PTm n) :
    let D := metric w m x
    Γ ⊢[PRAAx] matEq (metricGram (identityMat m) D m m) (matMul D D m m m) m m := by
  intro D
  exact matMul_congr_left D m m m
    (matEq_trans (matMul_id_right _ _ _) (transpose_diagMat m (weightList w m x)))

private theorem root_cell (w : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    let D := metric (isqrt w) m x
    let r := isqrt (inst2 w i x)
    Γ ⊢[PRAAx] cell (matMul D D m m m) i i ≐ natCode (r * r) := by
  simpa only [inst2,isqrt,subst_ap1] using square_cell (isqrt w) x hi

theorem rounded_lower (w : PTm 2) (m x : PTm n) :
    let D := metric (isqrt w) m x
    Γ ⊢[PRAAx] loewnerLe (matMul D D m m m) (metric w m x) m := by
  dsimp only
  refine loewner_of_diagonal (diagonal_square (metric_diagonal _ _ _)) (metric_diagonal _ _ _) ?_
  unfold diagLe
  ipra_enter [hi] using [subst_matMul,subst_metric,subst_cell,subst_rationalLE]
  exact rationalLE_congr (root_cell w (Syn.shift x) hi).eqSymm
    (metric_cell w (Syn.shift x) hi).eqSymm (natCode_order _ _ (isqrt_le _))

theorem rounded_upper (w : PTm 2) (hw : Γ ⊢[PRAAx] positiveWeights w m x) :
    let D := metric (isqrt w) m x
    Γ ⊢[PRAAx] loewnerLe (metric w m x) (scaleMat (natCode (num 4)) (matMul D D m m m) m m) m := by
  dsimp only
  refine loewner_of_diagonal (metric_diagonal _ _ _) (scale_diagonal _
    (diagonal_square (metric_diagonal _ _ _))) ?_
  unfold diagLe
  ipra_enter [hi] using [subst_scaleMat,subst_natCode,subst_matMul,subst_metric,subst_cell,subst_rationalLE]
  have b := four_sq_isqrt (hw.allOpen.wk.impE hi)
  have e := root_cell w (Syn.shift x) hi
  exact rationalLE_congr (metric_cell w (Syn.shift x) hi).eqSymm
    ((scaleMat_at _ _ _ _ _ _ hi hi).eqTrans
      ((multiply_congr (.eqRefl _) e).eqTrans (natCode_multiply _ _))).eqSymm (natCode_order _ _ b)

#print axioms four_sq_isqrt
#print axioms metric_square
#print axioms rounded_lower
#print axioms rounded_upper

end LeanProofs.IPRA.Analysis.RationalGramDiagonal
