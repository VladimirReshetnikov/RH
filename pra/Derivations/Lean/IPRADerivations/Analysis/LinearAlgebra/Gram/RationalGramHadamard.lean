import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramMixedHadamard
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramHadamardReal
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling

/-! # Hadamard's bound for a rational Gram determinant

For a square rational matrix `Y` and natural row weights `w`, the weighted
Gram table of the embedded matrix has determinant `(∏ w)·det(Y)²`. If the
metric `H` has determinant `∏ w`, this is the determinant of `Yᵀ H Y`.
The weighted Hadamard bound then caps that rational determinant by the
caps of the weighted squared column norms of `Y`. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalGramHadamard

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct product_lookup)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalValueEquality (value_equal_of_code)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalar_det_congr)
open GaussianScalarDeterminantColumnScaling (weightedColumns determinant_scale_columns)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open RationalArgmin (rationalLE rationalEq eq_le transitive)
open RationalArithmetic (multiply)
open RationalDeterminantGramFloor (gramProduct)
open RationalDeterminantGramMatrix (gramMatrix determinant_gram)
open RationalGaussianEmbedding (embed embed_equal embed_multiply embed_eq_iff)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open RationalScalarPowerGaussianEmbedding (power)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns mixed_weighted_gram_hadamard)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowWeightedGram (weightedAdjoint subst_weightedAdjoint weighted_adjoint_at weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The natural weight of a row as a Gaussian scalar. -/
def weight (w : PTm 2) : PTm 2 := naturalPoint w

theorem weight_at (w : PTm 2) (i x : PTm n) :
    inst2 (weight w) i x = naturalPoint (inst2 w i x) := by
  simp only [weight, inst2, subst_naturalPoint]

private theorem real_cell (Y m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] point (cell (matrix Y m m) i j) ≐ cell (matrix Y m m) i j :=
  (point_congr (matrix_lookup Y m m i j hi hj)).eqTrans
    ((point_embed _).eqTrans (matrix_lookup Y m m i j hi hj).eqSymm)

private theorem adjoint_cell (w : PTm 2) (Y m x r i : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (weightedAdjoint w (matrix Y m m) m m x) r i ≐
      qmul (inst2 (weight w) i x) (cell (transpose (matrix Y m m) m m) r i) := by
  rw [weight_at]
  exact (weighted_adjoint_at w (matrix Y m m) m m x hr hi).eqTrans
    (qmul_congr (.eqRefl _) ((real_cell Y m i r hi hr).eqTrans
      (transpose_lookup (matrix Y m m) m m r i hr hi).eqSymm))

/-- The weighted adjoint of an embedded rational matrix scales the
columns of its transpose by the row weights. -/
private theorem adjoint_columns (w : PTm 2) (Y m x : PTm n) :
    Γ ⊢[PRAAx] weightedColumns (weight w) (transpose (matrix Y m m) m m)
      (weightedAdjoint w (matrix Y m m) m m x) m x := by
  refine .allI (.impI (.allI (.impI ?_)))
  let m' := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m' :: List.map Fm.shift (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift)
  have hr : Δ ⊢[PRAAx] lt (var 1) m' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift m) Prf.hyp0).wk
  have hi : Δ ⊢[PRAAx] lt (var 0) m' := Prf.hyp0
  have e := adjoint_cell (Γ := Δ) w (Syn.shift (Syn.shift Y)) m' (Syn.shift (Syn.shift x))
    (var 1) (var 0) hr hi
  simpa only [Δ, m', Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, subst_weightedAdjoint,
    subst_transpose, subst_matrix] using e

/-- The weighted Gram table of an embedded square rational matrix has the
determinant of `Yᵀ H Y` when `det H` is the product of the weights. -/
theorem gram_determinant (w : PTm 2) (H Y m x : PTm n)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ qprod (weight w) m x) :
    Γ ⊢[PRAAx] embed (determinant (gramMatrix H Y m) m) ≐
      scalarDet (weightedGram w (matrix Y m m) m m x) m := by
  let A := matrix Y m m
  let P := weightedAdjoint w A m m x
  let E := embed (determinant Y m)
  let W := qprod (weight w) m x
  have cells : Γ ⊢[PRAAx] scalarCellsEqual (weightedGram w A m m x) (matrixProduct P A m) m := by
    refine .allI (.impI (.allI (.impI ?_)))
    let m' := Syn.shift (Syn.shift m)
    let Y' := Syn.shift (Syn.shift Y)
    let x' := Syn.shift (Syn.shift x)
    let Δ := lt (var 0) m' :: List.map Fm.shift (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift)
    have hi : Δ ⊢[PRAAx] lt (var 1) m' :=
      (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift m) Prf.hyp0).wk
    have hj : Δ ⊢[PRAAx] lt (var 0) m' := Prf.hyp0
    have e := (right_map_cell (weightedAdjoint w (matrix Y' m' m') m' m' x') (matrix Y' m' m')
        m' m' m' (var 1) (var 0) hi hj).eqTrans
      (product_lookup (weightedAdjoint w (matrix Y' m' m') m' m' x') (matrix Y' m' m') m'
        (var 1) (var 0) hi hj).eqSymm
    simpa only [Δ, A, P, m', Y', x', Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, subst_rightMap,
      subst_matrixProduct, subst_weightedAdjoint, subst_matrix, weightedGram] using
      value_equal_of_code e
  have root : Γ ⊢[PRAAx] scalarDet A m ≐ E := (determinant_embedding Y m).eqSymm
  have adjoint : Γ ⊢[PRAAx] scalarDet P m ≐ qmul W E :=
    (determinant_scale_columns (weight w) (transpose A m m) P m x (adjoint_columns w Y m x)).eqTrans
      (qmul_congr (.eqRefl W) ((scalar_det_transpose A m).eqTrans root))
  have left : Γ ⊢[PRAAx] scalarDet (weightedGram w A m m x) m ≐ qmul (qmul W E) E :=
    (scalar_det_congr _ _ m cells).eqTrans
      ((scalar_det_multiply P A m).eqTrans (qmul_congr adjoint root))
  have product : Γ ⊢[PRAAx] embed (gramProduct H Y m) ≐ qmul W (qmul E E) := by
    unfold gramProduct
    exact (embed_multiply _ _).eqTrans (qmul_congr hH (embed_multiply _ _))
  exact (embed_equal _ _ (determinant_gram H Y m)).eqTrans (product.eqTrans
    ((GaussianReciprocalHorner.qmul_associative W E E).eqSymm.eqTrans left.eqSymm))

/-- The rational Gram determinant is the real weighted determinant. -/
theorem gram_value (w : PTm 2) (H Y m x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ qprod (weight w) m x) :
    Γ ⊢[PRAAx] rationalEq (determinant (gramMatrix H Y m) m)
      (determinantValue w (matrix Y m m) m m x) :=
  (embed_eq_iff _ _).iffMp ((gram_determinant w H Y m x hH).eqTrans
    (weighted_gram_real_nonnegative w (matrix Y m m) m m x hm).andE₁)

/-- Hadamard's bound for `det(Yᵀ H Y)`. The first `r` weighted squared
column norms of `Y` are at most `L` and the others at most `M`. -/
theorem gram_hadamard (w : PTm 2) (H Y m r x L M : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ qprod (weight w) m x)
    (hr : Γ ⊢[PRAAx] le r m) (hL : Γ ⊢[PRAAx] sign L) (hM : Γ ⊢[PRAAx] sign M)
    (short : Γ ⊢[PRAAx] shortColumns w (matrix Y m m) m r x L)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (matrix Y m m) m m r x M) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m)
        (multiply (power L r) (power M (monus m r))) := by
  have e := gram_value w H Y m x hm hH
  have back : Γ ⊢[PRAAx] rationalEq (determinantValue w (matrix Y m m) m m x)
      (determinant (gramMatrix H Y m) m) := e.eqSymm
  exact .andI
    (transitive (weighted_gram_real_nonnegative w (matrix Y m m) m m x hm).andE₂ (eq_le back))
    (transitive (eq_le e)
      (mixed_weighted_gram_hadamard w (matrix Y m m) m m r x L M hr hL hM short aux))

#print axioms gram_determinant
#print axioms gram_value
#print axioms gram_hadamard

end LeanProofs.IPRA.Analysis.RationalGramHadamard
