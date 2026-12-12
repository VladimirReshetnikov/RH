import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMetricDimension

/-! The real numerator gives an effective cap on a Gram diagonal.
This prepares the finite diagonal searches in the metric tests. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGramPrice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positive positive_congr positive_embed positive_natural
  positive_sum natural_representation numerator)
open GaussianRationalHorner (scalar_congr qmul_canonical)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalConjugation (point)
open GaussianRationalNaturalScale (naturalPoint natural_point_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianTranslatedNonconstant (recode_eq)
open RationalSupMetric (denominatorOf)
open RationalGaussianEmbedding (axis_add_representation axis_negative)
open RationalRepresentations (represents_add represents_negative)
open SpreadOrthogonalProjector (gram adjoint_at subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q C i N : PTm n}

theorem upper (h : Γ ⊢[PRAAx] positive q) (a : Γ ⊢[PRAAx] le (numerator (fstT q)) C) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint C) q) := by
  let t := numerator (fstT q)
  let D := denominatorOf (fstT q)
  have d := RationalArgmin.denominator_positive (Γ := Γ) (fstT q)
  have g : Γ ⊢[PRAAx] le t (C*D) := le_trans a (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left _ d))
  have f : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (qnegative q)) (-(ZT.ofNat t)) D :=
    scalar_congr (fst_pair _ _).eqSymm (ZT.derive (by rfl)) (.eqRefl _)
      (represents_negative _ _ _ (natural_representation _ h.andE₂))
  have u := represents_add _ _ _ _ _ _ (SpreadNeighborSignedBound.natural (Γ := Γ) C) f
  refine positive_congr (axis_add_representation _ _ (positive_natural C).andE₁
    (axis_negative _ h.andE₁)).eqSymm (positive_embed _ ?_)
  apply GaussianRationalL1.nonnegative_of_representation _ (monus (C*D) t) D d
  refine scalar_congr (.eqRefl _) (ZT.derive ?_) (one_mul _) u
  have e := natEq (eq_add_of_le g)
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat]
  ipra_simps
  linear_combination e

theorem diagonal (H b : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] positive (cell (gram H b N) i i) := by
  refine positive_congr (right_map_cell _ _ _ _ _ _ _ hi hi).eqSymm ?_
  apply positive_sum
  ipra_enter [ht] with [hi] using [subst_scalarData,subst_adjoint,GaussianPositiveRealArithmetic.subst_positive]
  refine positive_congr ((scalar_body_at _ _ _ _ _).eqTrans
    (qmul_congr (adjoint_at _ _ _ _ _ ht hi) (.eqRefl _))).eqSymm ?_
  exact positive_congr ((qmul_congr natural_point_one (.eqRefl _)).eqTrans
    ((GaussianRationalFiniteProduct.raw_one_left _).eqTrans (recode_eq _ (qmul_canonical _ _))))
    (SpreadNeighborGramDeterminant.square one _)

#print axioms upper
#print axioms diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGramPrice
