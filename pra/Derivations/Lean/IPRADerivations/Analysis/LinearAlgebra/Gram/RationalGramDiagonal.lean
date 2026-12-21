import IPRADerivations.Core.BindTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScalarDotSupport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFrame
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitPlaceComparison
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductNonzero
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # The diagonal metric of a table of natural weights

The rational diagonal matrix whose entries are the row weights has the
product of the weights as its determinant. It is therefore a metric to
which Hadamard's bound for a rational Gram determinant applies with no
further hypothesis on the metric. With positive weights it is nonsingular.

A metric `Lᵀ D L` with `D` this diagonal matrix and `L` a square rational
matrix is presented by the frame `L`. Every positive definite rational
form has this shape. The bound for `det(Yᵀ (Lᵀ D L) Y)` then needs caps
on the weighted squared norms of the columns of `L Y` only. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalGramDiagonal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode
  subst_sequence)
open LeanProofs.IPRA.Foundations.Table (sameCells sameList)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalar_dot_single)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRightMapCode (table_eq_right_map right_map_congr)
open GaussianRationalFiniteProduct (qprod product_congr_bounded)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix gram_matrix_nonzero)
open RationalGramFrame (framed framed_hadamard framed_bounded matrix_gram)
open GaussianScalarDeterminant (scalarDet)
open TerminalRowGramChange (adjoint subst_adjoint adjoint_at)
open TerminalRowWeightedGram (weightedGram weightedAdjoint subst_weightedAdjoint weighted_adjoint_at)
open RationalGaussianEmbedding (embed embed_congr embed_equal embed_zero)
open RationalGaussianRealPart (embedBody)
open RationalGramBound (ratio gram_bounded)
open RationalGramHadamard (weight weight_at gram_hadamard gram_determinant)
open RationalMonicSplitPlaceComparison (diagonal subst_diagonal diagonal_determinant)
open RationalDivision (positive_nonzero rationalEq_of_eq)
open RationalPrimeValuation (nonzero subst_nonzero nonzero_iff_of_rationalEq)
open RationalProductBounds (nonzero_product)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant product_embedding)
open RationalScalarPowerGaussianEmbedding (power)
open GaussianPositiveRealArithmetic (sign)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)
open private factorBody diagonalEntry diagonal_cell from
  IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitPlaceComparison
open private natural_point_embed from IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramDiagonal

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The weights of the first `m` rows as rational scalars. -/
def weightList (w : PTm 2) (m x : PTm n) : PTm n := sequence (natCode w) m x
ipra_subst weightList [subst_sequence]

/-- The diagonal metric with these weights. -/
def metric (w : PTm 2) (m x : PTm n) : PTm n := diagonal (weightList w m x) m
ipra_subst metric [subst_diagonal, subst_weightList]

theorem weight_read (w : PTm 2) (m x k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] entry (weightList w m x) k ≐ natCode (inst2 w k x) := by
  simpa only [weightList, inst2, subst_natCode] using sequence_decode (natCode w) (x := x) hk

theorem weight_entry (w : PTm 2) (m x k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] embed (entry (weightList w m x) k) ≐ inst2 (weight w) k x := by
  rw [weight_at]
  exact (embed_congr (weight_read w m x k hk)).eqTrans (natural_point_embed _).eqSymm

/-- Right multiplication by the diagonal metric scales column `k` by its weight.
Only the summand at the output column survives. -/
theorem right_map_metric_at (w : PTm 2) (A m b x i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] cell (rightMap A (matrix (metric w b x) b b) m b b) i k ≐
      qmul (naturalPoint (inst2 w k x)) (cell A i k) := by
  refine (right_map_cell A (matrix (metric w b x) b b) m b b i k hi hk).eqTrans ?_
  refine (scalar_dot_single A (matrix (metric w b x) b b) k b i k hk ?_).eqTrans ?_
  · ipra_enter [hr,ne] with [hk] using [subst_matrix, subst_metric]
    ipra_scope r _ _ shifting [b,x,k]
    have e := (diagonal_cell (weightList w b' x') b' r k' hr hk).eqTrans
      (RationalArithmetic.select_zero _ _ _ (eqb_of_ne ne))
    have z := (matrix_lookup (metric w b' x') b' b' r k' hr hk).eqTrans
      ((embed_congr e).eqTrans embed_zero)
    exact (qmul_congr (.eqRefl _) z).eqTrans (qmul_zero_right _)
  · have d := (diagonal_cell (weightList w b x) b k k hk hk).eqTrans
      (RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl k)))
    have e := weight_entry w b x k hk
    rw [weight_at] at e
    have v := (matrix_lookup (metric w b x) b b k k hk hk).eqTrans ((embed_congr d).eqTrans e)
    exact (qmul_congr (.eqRefl _) v).eqTrans (qmul_commutative _ _)

/-- Weighting the adjoint of a rectangular table is right multiplication by the diagonal metric. -/
theorem weighted_adjoint_metric (w : PTm 2) (A b m x : PTm n) :
    Γ ⊢[PRAAx] weightedAdjoint w A b m x ≐
      rightMap (adjoint A b m) (matrix (metric w b x) b b) m b b := by
  refine table_eq_right_map _ _ _ _ _ _ _ ?_
  unfold sameCells sameList
  ipra_bind i hi, k hk shifting [A,b,m,x]
    using [subst_weightedAdjoint, subst_rightMap, subst_adjoint, subst_matrix, subst_metric]
  exact (weighted_adjoint_at w A' b' m' x' hi hk).eqTrans
    ((qmul_congr (.eqRefl _) (adjoint_at A' b' m' i k hi hk).eqSymm).eqTrans
      (right_map_metric_at w (adjoint A' b' m') m' b' x' i k hi hk).eqSymm)

/-- The determinant of the diagonal metric is the product of the weights. -/
theorem metric_determinant (w : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] embed (determinant (metric w m x) m) ≐ qprod (weight w) m x := by
  let S := weightList w m x
  have terms : Γ ⊢[PRAAx] termsEqual (embedBody factorBody) (weight w) m S x := by
    refine .allI (.impI ?_)
    have e := weight_entry (Γ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) w (Syn.shift m)
      (Syn.shift x) (var 0) Prf.hyp0
    simpa only [S, embedBody, factorBody, inst2, RationalGaussianEmbedding.subst_embed, subst_entry,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Syn.shift, subst_weightList] using e
  exact (embed_equal _ _ (diagonal_determinant S m)).eqTrans
    ((product_embedding factorBody m S).eqTrans (product_congr_bounded _ _ m S x terms))

/-- Hadamard's bound for the Gram determinant in the diagonal metric. -/
theorem metric_hadamard (w : PTm 2) (Y m r x L M : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hr : Γ ⊢[PRAAx] le r m) (hL : Γ ⊢[PRAAx] sign L) (hM : Γ ⊢[PRAAx] sign M)
    (short : Γ ⊢[PRAAx] shortColumns w (matrix Y m m) m r x L)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (matrix Y m m) m m r x M) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix (metric w m x) Y m) m) ⋏
      rationalLE (determinant (gramMatrix (metric w m x) Y m) m)
        (multiply (power L r) (power M (monus m r))) :=
  gram_hadamard w (metric w m x) Y m r x L M hm (metric_determinant w m x) hr hL hM short aux

/-- The same bound as one natural fraction. -/
theorem metric_bounded (w : PTm 2) (Y m r x a b c e : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hr : Γ ⊢[PRAAx] le r m) (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le one e)
    (short : Γ ⊢[PRAAx] shortColumns w (matrix Y m m) m r x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (matrix Y m m) m m r x (ratio c e)) :
    Γ ⊢[PRAAx] bounded (embed (determinant (gramMatrix (metric w m x) Y m) m))
      (pw a r*pw c (monus m r)) (pw b r*pw e (monus m r)) :=
  gram_bounded w (metric w m x) Y m r x a b c e hm (metric_determinant w m x) hr hb he short aux

/-- Every weight of the first `m` rows is positive. -/
def positiveWeights (w : PTm 2) (m x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ le one (inst2 w (var 0) (Syn.shift x)))
ipra_subst positiveWeights [Syn.subst_shift, Syn.shift_subst]

/-- With positive weights the diagonal metric is nonsingular. -/
theorem metric_nonzero (w : PTm 2) (m x : PTm n) (h : Γ ⊢[PRAAx] positiveWeights w m x) :
    Γ ⊢[PRAAx] nonzero (determinant (metric w m x) m) := by
  refine (nonzero_iff_of_rationalEq (diagonal_determinant (weightList w m x) m)).iffMpr
    (nonzero_product factorBody m _ ?_)
  ipra_enter [hi] using [factorBody, inst2, subst_entry, subst_weightList, subst_nonzero,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have e := weight_read w (Syn.shift m) (Syn.shift x) (var 0) hi
  exact (nonzero_iff_of_rationalEq (rationalEq_of_eq e)).iffMpr
    (positive_nonzero (positive_natCode_of_pos (h.allOpen.wk.impE hi)))

/-- The metric `Lᵀ D L`, where `D` is the diagonal matrix of the weights. -/
def certified (w : PTm 2) (L m x : PTm n) : PTm n := gramMatrix (metric w m x) L m
ipra_subst certified [subst_gramMatrix, subst_metric]

/-- The entire embedded code of `Lᵀ D L` is the weighted Gram table of `L`. -/
theorem certified_matrix (w : PTm 2) (L m x : PTm n) :
    Γ ⊢[PRAAx] matrix (certified w L m x) m m ≐ weightedGram w (matrix L m m) m m x :=
  (matrix_gram (metric w m x) L m).eqTrans
    (right_map_congr m m m (weighted_adjoint_metric w (matrix L m m) m m x).eqSymm (.eqRefl _))

/-- The embedded matrix `L` is a frame for `Lᵀ D L`. -/
theorem certified_frame (w : PTm 2) (L m x : PTm n) :
    Γ ⊢[PRAAx] embed (determinant (certified w L m x) m) ≐
      scalarDet (weightedGram w (matrix L m m) m m x) m :=
  gram_determinant w (metric w m x) L m x (metric_determinant w m x)

/-- With positive weights and nonsingular `L` the metric is nonsingular. -/
theorem certified_nonzero (w : PTm 2) (L m x : PTm n)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x) (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) :
    Γ ⊢[PRAAx] nonzero (determinant (certified w L m x) m) :=
  gram_matrix_nonzero (metric_nonzero w m x pos) hL

/-- Hadamard's bound for `det(Yᵀ (Lᵀ D L) Y)` from caps on the weighted
squared norms of the columns of `L Y`. -/
theorem certified_hadamard (w : PTm 2) (L Y m r x K M : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hr : Γ ⊢[PRAAx] le r m) (hK : Γ ⊢[PRAAx] sign K) (hM : Γ ⊢[PRAAx] sign M)
    (short : Γ ⊢[PRAAx] shortColumns w (framed (matrix L m m) Y m m) m r x K)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed (matrix L m m) Y m m) m m r x M) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix (certified w L m x) Y m) m) ⋏
      rationalLE (determinant (gramMatrix (certified w L m x) Y m) m)
        (multiply (power K r) (power M (monus m r))) :=
  framed_hadamard w (matrix L m m) (certified w L m x) Y m m r x K M hm
    (certified_frame w L m x) hr hK hM short aux

/-- The same bound as one natural fraction. -/
theorem certified_bounded (w : PTm 2) (L Y m r x a b c e : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hr : Γ ⊢[PRAAx] le r m) (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le one e)
    (short : Γ ⊢[PRAAx] shortColumns w (framed (matrix L m m) Y m m) m r x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed (matrix L m m) Y m m) m m r x (ratio c e)) :
    Γ ⊢[PRAAx] bounded (embed (determinant (gramMatrix (certified w L m x) Y m) m))
      (pw a r*pw c (monus m r)) (pw b r*pw e (monus m r)) :=
  framed_bounded w (matrix L m m) (certified w L m x) Y m m r x a b c e hm
    (certified_frame w L m x) hr hb he short aux

#print axioms right_map_metric_at
#print axioms weighted_adjoint_metric
#print axioms certified_matrix
#print axioms metric_determinant
#print axioms certified_frame
#print axioms certified_nonzero
#print axioms certified_hadamard
#print axioms certified_bounded
#print axioms metric_nonzero
#print axioms metric_hadamard
#print axioms metric_bounded

end LeanProofs.IPRA.Analysis.RationalGramDiagonal
