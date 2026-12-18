import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramPivotOrder
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianProduct

/-! # The exact Gram determinant of an embedded rational rectangle

The unit-weight Gaussian adjoint agrees with the rational transpose.
Consequently, even the normalized codes of the two Gram determinants
agree. No rank or nonemptiness assumption is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalGaussianProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_congr point_embed)
open GaussianRationalNaturalScale (naturalPoint natural_point_one subst_naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open RationalGaussianEmbedding (embed embed_congr embed_canonical subst_embed)
open RationalMatrixAlgebra (matMul matEq matEq_at)
open RationalNormalForm (normalize_fixed_point)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_well_formed determinant_real_part)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowWeightedGram (weightedAdjoint weighted_adjoint_at subst_weightedAdjoint weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A T B m k : PTm n}

theorem unit_adjoint_cell (x : PTm n) (h : Γ ⊢[PRAAx] embeds A T m k) {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (transpose A m k) i j) ≐ cell (weightedAdjoint one T m k x) i j := by
  have u : Γ ⊢[PRAAx] naturalPoint (inst2 one j x) ≐ qone := by
    have a : Γ ⊢[PRAAx] inst2 one j x ≐ one := by ipra_eval
    ipra_rw [a] using [subst_naturalPoint]
    exact natural_point_one
  refine (embed_congr (transpose_lookup _ _ _ _ _ hi hj)).eqTrans ?_
  exact (qmul_one_right _ (embed_canonical _)).eqSymm.eqTrans
    ((qmul_commutative _ _).eqTrans ((qmul_congr u.eqSymm
      ((point_embed _).eqSymm.eqTrans (point_congr (at_cell h hj hi)))).eqTrans
      (weighted_adjoint_at one T m k x hi hj).eqSymm))

theorem unit_adjoint (x : PTm n) (h : Γ ⊢[PRAAx] embeds A T m k) :
    Γ ⊢[PRAAx] embeds (transpose A m k) (weightedAdjoint one T m k x) k m := by
  unfold embeds embedRow
  ipra_enter [hi,hj] with [h] using [subst_embeds,subst_cell,subst_embed,subst_transpose,subst_weightedAdjoint]
  exact unit_adjoint_cell _ h hi hj

theorem unit_gram (x : PTm n) (h : Γ ⊢[PRAAx] embeds A T m k) :
    Γ ⊢[PRAAx] embeds (matMul (transpose A m k) A k m k) (weightedGram one T m k x) k k :=
  product (unit_adjoint x h) h

theorem determinant_exact (h : Γ ⊢[PRAAx] embeds A T m m) :
    Γ ⊢[PRAAx] fstT (scalarDet T m) ≐ determinant A m := by
  have e : Γ ⊢[PRAAx] scalarCellsEqual T (matrix A m m) m := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi,hj] with [h] using [subst_embeds,subst_cell,subst_matrix,subst_valueEqual]
    exact value_equal_of_code ((at_cell h hi hj).eqSymm.eqTrans (matrix_lookup _ _ _ _ _ hi hj).eqSymm)
  exact (congrFst (scalar_det_congr _ _ _ e)).eqTrans ((determinant_real_part _ _).eqTrans
    (normalize_fixed_point _ (determinant_well_formed _ _)))

theorem transfer (h : Γ ⊢[PRAAx] embeds A T m k) (eq : Γ ⊢[PRAAx] matEq A B m k) :
    Γ ⊢[PRAAx] embeds B T m k := by
  unfold embeds embedRow
  ipra_enter [hi,hj] with [h,eq] using [subst_embeds,subst_cell,subst_embed,RationalMatrixAlgebra.subst_matEq]
  exact (RationalGaussianEmbedding.embed_equal _ _ (matEq_at eq hi hj)).eqSymm.eqTrans (at_cell h hi hj)

theorem determinant_gram (x : PTm n) (h : Γ ⊢[PRAAx] embeds A T m k) :
    Γ ⊢[PRAAx] determinantValue one T m k x ≐ determinant (matMul (transpose A m k) A k m k) k :=
  determinant_exact (unit_gram x h)

#print axioms unit_adjoint
#print axioms determinant_exact
#print axioms transfer
#print axioms determinant_gram

end LeanProofs.IPRA.Analysis.RationalGaussianProduct
