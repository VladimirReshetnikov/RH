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
entries of `Yᵀ H Y`. The hypothesis here is on `det H` only. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalGramFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet)
open RationalArgmin (rationalLE rationalEq eq_le transitive)
open RationalArithmetic (multiply)
open RationalDeterminantGramFloor (gramProduct)
open RationalDeterminantGramMatrix (gramMatrix determinant_gram)
open RationalGaussianEmbedding (embed embed_equal embed_multiply embed_eq_iff)
open RationalGramBound (ratio ratio_sign fraction_bounded)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open RationalScalarPowerGaussianEmbedding (power)
open TerminalRowGramChange (weighted_gram_change_determinant)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns mixed_weighted_gram_hadamard)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowWeightedGram (weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The columns of the rational matrix `Y` read in the frame `A`. -/
def framed (A Y b m : PTm n) : PTm n := rightMap A (matrix Y m m) b m m
ipra_subst framed [subst_rightMap, subst_matrix]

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
        (multiply (power L r) (power M (monus m r))) := by
  have real := weighted_gram_real_nonnegative w (framed A Y b m) b m x hb
  have e : Γ ⊢[PRAAx] rationalEq (determinant (gramMatrix H Y m) m)
      (determinantValue w (framed A Y b m) b m x) :=
    (embed_eq_iff _ _).iffMp ((framed_determinant w A H Y b m x hH).eqTrans real.andE₁)
  have back : Γ ⊢[PRAAx] rationalEq (determinantValue w (framed A Y b m) b m x)
      (determinant (gramMatrix H Y m) m) := e.eqSymm
  exact .andI (transitive real.andE₂ (eq_le back))
    (transitive (eq_le e)
      (mixed_weighted_gram_hadamard w (framed A Y b m) b m r x L M hr hL hM short aux))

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

#print axioms framed_determinant
#print axioms framed_hadamard
#print axioms framed_bounded

end LeanProofs.IPRA.Analysis.RationalGramFrame
