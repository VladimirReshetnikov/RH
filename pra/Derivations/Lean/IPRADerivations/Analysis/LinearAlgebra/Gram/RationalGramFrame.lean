import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramChange

/-! # Hadamard's bound for a metric presented by a weighted frame

A metric `H` is given with a table `A` of `b` rows and natural row
weights `w` whose weighted Gram determinant is `det H`. This is how a
positive definite rational form is presented as a weighted sum of
squares of linear forms. The determinant of `Yᵀ H Y` is then the
weighted Gram determinant of the columns of `Y` read in the frame, and
Hadamard's bound caps it by the weighted squared norms of those columns.
When `H` is the Gram matrix of the frame, these norms are the diagonal
entries of `Yᵀ H Y`. The determinant bounds need only the weaker
hypothesis on `det H`. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalGramFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRightMapCode (right_map_square right_map_congr right_map_compose)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalDeterminantGramFloor (gramProduct)
open RationalDeterminantGramMatrix (gramMatrix determinant_gram)
open RationalGaussianEmbedding (embed embed_congr embed_equal embed_multiply)
open RationalGramBound (ratio ratio_sign fraction_bounded)
open RationalGramHadamard (bound_of_weighted_det)
open RationalMatrixProductDeterminant (product matrix_product)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open RationalScalarPowerGaussianEmbedding (power)
open TerminalRowGramChange (adjoint subst_adjoint adjoint_at weighted_gram_right_map
  weighted_gram_change_determinant)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns mixed_weighted_gram_hadamard)
open TerminalRowWeightedGram (weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The columns of the rational matrix `Y` read in the frame `A`. -/
def framed (A Y b m : PTm n) : PTm n := rightMap A (matrix Y m m) b m m
ipra_subst framed [subst_rightMap, subst_matrix]

/-- Read a cell of a rational table from an equality of its embedded code. -/
theorem cell_of_matrix_eq {H B b m i j : PTm n} (h : Γ ⊢[PRAAx] matrix H b m ≐ B)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell H i j) ≐ cell B i j :=
  (matrix_lookup H b m i j hi hj).eqSymm.eqTrans (cell_congr h (.eqRefl i) (.eqRefl j))

/-- Real entries are fixed by conjugation, so rational transpose embeds as adjoint. -/
theorem matrix_transpose_adjoint (Y b m : PTm n) :
    Γ ⊢[PRAAx] matrix (transpose Y b m) m b ≐ adjoint (matrix Y b m) b m := by
  ipra_table_ext [hi,hj] using [subst_matrix, subst_adjoint, subst_transpose]
  ipra_scope [i,j] _ _ shifting [Y,b,m]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans
    ((embed_congr (transpose_lookup Y' b' m' i j hi hj)).eqTrans
      ((point_embed _).eqSymm.eqTrans
        ((point_congr (matrix_lookup Y' b' m' j i hj hi).eqSymm).eqTrans
          (adjoint_at _ _ _ _ _ hi hj).eqSymm)))

private theorem matrix_product_map (A B m : PTm n) :
    Γ ⊢[PRAAx] matrix (product A B m) m m ≐ rightMap (matrix A m m) (matrix B m m) m m m :=
  (matrix_product A B m).eqTrans (right_map_square _ _ _).eqSymm

/-- The embedding sends the complete rational Gram table to the Gaussian product `Y* H Y`. -/
theorem matrix_gram (H Y m : PTm n) :
    Γ ⊢[PRAAx] matrix (gramMatrix H Y m) m m ≐
      rightMap (rightMap (adjoint (matrix Y m m) m m) (matrix H m m) m m m) (matrix Y m m) m m m :=
  (matrix_product_map (product (transpose Y m m) H m) Y m).eqTrans
    (right_map_congr m m m ((matrix_product_map (transpose Y m m) H m).eqTrans
      (right_map_congr m m m (matrix_transpose_adjoint Y m m) (.eqRefl _))) (.eqRefl _))

/-- A change of columns preserves the whole weighted Gram representation of a metric. -/
theorem framed_gram_code (w : PTm 2) (A H Y b m x : PTm n)
    (h : Γ ⊢[PRAAx] matrix H m m ≐ weightedGram w A b m x) :
    Γ ⊢[PRAAx] matrix (gramMatrix H Y m) m m ≐ weightedGram w (framed A Y b m) b m x := by
  let T := matrix Y m m
  let C := adjoint T m m
  refine (matrix_gram H Y m).eqTrans ?_
  exact (right_map_congr m m m (right_map_congr m m m (.eqRefl C) h) (.eqRefl T)).eqTrans
    ((right_map_compose C (weightedGram w A b m x) T m m m m).eqTrans
      (weighted_gram_right_map w A T b m m x).eqSymm)

/-- If `det H` is the weighted Gram determinant of the frame, then
`det(Yᵀ H Y)` is the weighted Gram determinant of the framed columns. -/
theorem framed_determinant (w : PTm 2) (A H Y b m x : PTm n)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ scalarDet (weightedGram w A b m x) m) :
    Γ ⊢[PRAAx] embed (determinant (gramMatrix H Y m) m) ≐
      scalarDet (weightedGram w (framed A Y b m) b m x) m := by
  let T := matrix Y m m
  let E := embed (determinant Y m)
  let G := scalarDet (weightedGram w A b m x) m
  have root : Γ ⊢[PRAAx] scalarDet T m ≐ E := (determinant_embedding Y m).eqSymm
  have factor : Γ ⊢[PRAAx] qmul (point (scalarDet T m)) (scalarDet T m) ≐ qmul E E :=
    qmul_congr ((point_congr root).eqTrans (point_embed _)) root
  have product : Γ ⊢[PRAAx] embed (gramProduct H Y m) ≐ qmul G (qmul E E) := by
    unfold gramProduct
    exact (embed_multiply _ _).eqTrans (qmul_congr hH (embed_multiply _ _))
  exact (embed_equal _ _ (determinant_gram H Y m)).eqTrans (product.eqTrans
    ((qmul_commutative G (qmul E E)).eqTrans ((qmul_congr factor.eqSymm (.eqRefl G)).eqTrans
      (weighted_gram_change_determinant w A T b m x).eqSymm)))

/-- Hadamard's bound for `det(Yᵀ H Y)` from caps on the weighted squared
norms of the framed columns: `L` for the first `r`, `M` for the others. -/
theorem framed_hadamard (w : PTm 2) (A H Y b m r x L M : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ scalarDet (weightedGram w A b m x) m)
    (hr : Γ ⊢[PRAAx] le r m) (hL : Γ ⊢[PRAAx] sign L) (hM : Γ ⊢[PRAAx] sign M)
    (short : Γ ⊢[PRAAx] shortColumns w (framed A Y b m) b r x L)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed A Y b m) b m r x M) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m)
        (multiply (power L r) (power M (monus m r))) :=
  bound_of_weighted_det hb (framed_determinant w A H Y b m x hH)
    (mixed_weighted_gram_hadamard w (framed A Y b m) b m r x L M hr hL hM short aux)

/-- The same bound as one natural fraction, for caps `a/b'` and `c/e`. -/
theorem framed_bounded (w : PTm 2) (A H Y b m r x a b' c e : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ scalarDet (weightedGram w A b m x) m)
    (hr : Γ ⊢[PRAAx] le r m) (hb' : Γ ⊢[PRAAx] le one b') (he : Γ ⊢[PRAAx] le one e)
    (short : Γ ⊢[PRAAx] shortColumns w (framed A Y b m) b r x (ratio a b'))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed A Y b m) b m r x (ratio c e)) :
    Γ ⊢[PRAAx] bounded (embed (determinant (gramMatrix H Y m) m))
      (pw a r*pw c (monus m r)) (pw b' r*pw e (monus m r)) := by
  have h := framed_hadamard w A H Y b m r x (ratio a b') (ratio c e) hb hH hr
    (ratio_sign a b' hb') (ratio_sign c e he) short aux
  exact fraction_bounded _ a b' c e r (monus m r) hb' he h.andE₁ h.andE₂

#print axioms cell_of_matrix_eq
#print axioms matrix_transpose_adjoint
#print axioms matrix_gram
#print axioms framed_gram_code
#print axioms framed_determinant
#print axioms framed_hadamard
#print axioms framed_bounded

end LeanProofs.IPRA.Analysis.RationalGramFrame
