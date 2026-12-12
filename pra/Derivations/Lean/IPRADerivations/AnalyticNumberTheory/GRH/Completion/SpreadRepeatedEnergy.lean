import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCenteredTrace
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-! Cancel a common multiplicity in a Gaussian energy estimate.
A table of J rows with the same squared norm x has energy J x.
The common row bound is obtained inside iPRA even when J depends
on the arithmetic input. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRepeatedEnergy

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (ofGaussian_represents ofGaussian_canonical represents_congr qmul)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_from_representation positive_multiply positive_congr)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product natural_point_mul)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open SpreadGramError (unitFraction sub_congr)
open SpreadMatrixTrace (tr diagonal_at cyclic)
open SpreadMatrixCompression (energy rowGram)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def copies (Z J N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶ cell (Syn.shift (rowGram Z J N)) (var 0) (var 0) ≐ Syn.shift x)

theorem repeated (Z J N x : PTm n) (h : Γ ⊢[PRAAx] copies Z J N x) :
    Γ ⊢[PRAAx] energy Z J N ≐ qmul (naturalPoint J) x := by
  have e : Γ ⊢[PRAAx] tr (rowGram Z J N) J ≐ GaussianRationalFiniteSum.sum constantBody J x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi]
    rw [diagonal_at]
    simpa only [Syn.shift,SpreadMatrixCompression.subst_rowGram] using h.allOpen.wk.impE hi
  exact (cyclic (adjoint Z J N) Z N J).eqTrans (e.eqTrans
    ((constant_sum x J).eqTrans (natScale_as_product J x)))

private theorem fraction (J : PTm n) (hj : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] positive (unitFraction J) := by
  refine positive_from_representation _ one J (ofGaussian_canonical _ _ hj) hj ?_
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (ofGaussian_represents _ _ hj)
  apply GaussianRootAlgebra.equal_of_values <;>
    simp [GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one,RationalGaussianEmbedding.native,
      ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]

private theorem unscale (J d x : PTm n) (hj : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] qmul (unitFraction J) (qsub (qmul (naturalPoint J) (naturalPoint d))
      (qmul (naturalPoint J) x)) ≐ qsub (naturalPoint d) x := by
  unfold unitFraction naturalPoint
  ipra_gauss_eq with [hj]

theorem cancel (Z J N x d : PTm n) (hj : Γ ⊢[PRAAx] le one J)
    (h : Γ ⊢[PRAAx] copies Z J N x)
    (cap : Γ ⊢[PRAAx] positive (qsub (naturalPoint (J*d)) (energy Z J N))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d) x) := by
  have price := positive_congr (sub_congr (natural_point_mul J d).eqSymm (repeated _ _ _ _ h)) cap
  exact positive_congr (unscale J d x hj) (positive_multiply _ _ (fraction J hj) price)

#print axioms cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRepeatedEnergy
