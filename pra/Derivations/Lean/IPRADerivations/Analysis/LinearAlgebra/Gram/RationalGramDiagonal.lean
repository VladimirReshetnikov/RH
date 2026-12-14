import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFrame
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitPlaceComparison
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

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
open GaussianRationalFiniteProduct (qprod product_congr_bounded)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix gram_matrix_value)
open RationalGramFrame (framed framed_hadamard framed_bounded)
open GaussianScalarDeterminant (scalarDet)
open TerminalRowWeightedGram (weightedGram)
open RationalGaussianEmbedding (embed embed_congr embed_equal)
open RationalGaussianRealPart (embedBody)
open RationalGramBound (ratio gram_bounded)
open RationalGramHadamard (weight weight_at gram_hadamard gram_determinant)
open RationalMonicSplitPlaceComparison (diagonal subst_diagonal diagonal_determinant nonzeroEntries
  diagonal_determinant_valuation)
open RationalPrimeValuation (nonzero value_of_representation)
open GaussianRationalHorner (scalar_congr)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant product_embedding)
open RationalScalarPowerGaussianEmbedding (power)
open GaussianPositiveRealArithmetic (sign)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)
open private factorBody from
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

private theorem entry_nonzero (w : PTm 2) (m x k : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (hw : Γ ⊢[PRAAx] le one (inst2 w k x)) : Γ ⊢[PRAAx] nonzero (entry (weightList w m x) k) := by
  have rep := scalar_congr (weight_read w m x k hk).eqSymm (ZT.derive rfl) (.eqRefl one)
    (natCode_represents (inst2 w k x))
  exact (value_of_representation two _ one (ZT.ofNat (inst2 w k x)) AnalyticNumberTheory.PhiLower.prime_two
    (le_congr (.eqRefl _) (zabs_ofNat _).eqSymm hw) (le_refl one) rep).andE₁

/-- With positive weights the diagonal metric is nonsingular. -/
theorem metric_nonzero (w : PTm 2) (m x : PTm n) (h : Γ ⊢[PRAAx] positiveWeights w m x) :
    Γ ⊢[PRAAx] nonzero (determinant (metric w m x) m) := by
  have hs : Γ ⊢[PRAAx] nonzeroEntries (weightList w m x) m := by
    refine .allI (.impI ?_)
    have e := entry_nonzero (Γ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) w (Syn.shift m)
      (Syn.shift x) (var 0) Prf.hyp0 (h.allOpen.wk.impE Prf.hyp0)
    simpa only [Syn.shift, subst_weightList] using e
  exact (diagonal_determinant_valuation two _ m AnalyticNumberTheory.PhiLower.prime_two hs).andE₁

/-- The metric `Lᵀ D L`, where `D` is the diagonal matrix of the weights. -/
def certified (w : PTm 2) (L m x : PTm n) : PTm n := gramMatrix (metric w m x) L m
ipra_subst certified [subst_gramMatrix, subst_metric]

/-- The embedded matrix `L` is a frame for `Lᵀ D L`. -/
theorem certified_frame (w : PTm 2) (L m x : PTm n) :
    Γ ⊢[PRAAx] embed (determinant (certified w L m x) m) ≐
      scalarDet (weightedGram w (matrix L m m) m m x) m :=
  gram_determinant w (metric w m x) L m x (metric_determinant w m x)

/-- With positive weights and nonsingular `L` the metric is nonsingular. -/
theorem certified_nonzero (w : PTm 2) (L m x : PTm n)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x) (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) :
    Γ ⊢[PRAAx] nonzero (determinant (certified w L m x) m) :=
  (gram_matrix_value two (metric w m x) L m AnalyticNumberTheory.PhiLower.prime_two
    (metric_nonzero w m x pos) hL).andE₁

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

#print axioms metric_determinant
#print axioms certified_frame
#print axioms certified_nonzero
#print axioms certified_hadamard
#print axioms certified_bounded
#print axioms metric_nonzero
#print axioms metric_hadamard
#print axioms metric_bounded

end LeanProofs.IPRA.Analysis.RationalGramDiagonal
