import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselSquares

/-! Each projection coefficient has norm at most two because
the price test bounds the sum of all their squared norms by two. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd represents represents_congr)
open GaussianRationalMetric (bounded qsub subst_qsub qsub_canonical)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_natural subst_positive)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents subst_naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRootAlgebra (re_scale im_scale re_one im_one equal_of_values)
open ComplexLogarithmRemainder (eval_re_code eval_im_code normSq)
open RationalGaussianEmbedding (embed_from_representation)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMonicReconstruction
  (spike spikeBody spikeData spike_hit spike_miss spike_body_at active_on spike_sum subst_spikeData)
open SpreadGramError (mixed_at mixedTerm sub_congr subst_inner)
open SpreadProjectionPairing (gap sum_gap gap_cancel orthogonal)
open SpreadClassPairing (coeff coeff_energy)
open GaussianPolynomialDeterminantTerms (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem single (X : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] positive (qsub (inst2 (mixedTerm X X) j (pairT x x))
      (inst2 spikeBody j (spikeData i (square (inst2 X i x))))) := by
  refine positive_congr (sub_congr (mixed_at X X _ _ _) (spike_body_at _ _ _)).eqSymm ?_
  ipra_cases (eq_or_ne j i) as [hit,miss]
  · ipra_rw [spike_hit _ _ _ hit, congrInst2 X hit (.eqRefl x)]
      using [subst_positive,subst_qsub,subst_qmul,subst_point]
    exact positive_congr (q := GaussianRationalHorner.qzero) (by unfold square; ipra_gauss_eq)
      GaussianPositiveRealArithmetic.positive_zero
  · ipra_rw [spike_miss _ _ _ miss] using [subst_positive,subst_qsub]
    exact positive_congr (by unfold square; ipra_gauss_eq) (square_positive (inst2 X j x))

theorem summand (X : PTm 2) (G x i : PTm n) (hi : Γ ⊢[PRAAx] lt i G) :
    Γ ⊢[PRAAx] positive (qsub (SpreadGramError.inner X X G x x) (square (inst2 X i x))) := by
  let u := square (inst2 X i x)
  let v := spikeData i u
  let a := sum spikeBody G v
  have e : Γ ⊢[PRAAx] a ≐ u := (spike_sum _ _ _ (GaussianRationalHorner.qmul_canonical _ _)).eqTrans
    (active_on _ _ _ hi)
  refine positive_congr ((gap_cancel _ a).eqTrans (sub_congr (.eqRefl _) e)) ?_
  unfold a v u SpreadGramError.inner
  refine sum_gap _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hj] using [SpreadProjectionPairing.subst_gap,subst_spikeData,subst_square]
  exact positive_congr (gap_cancel _ _).eqSymm (single X _ _ _)

theorem coeff_cap (G K P : PTm n) (hg : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] orthogonal P G)
    (cost : Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (qmul (naturalPoint (K*K)) (cell P zero zero)))) :
    Γ ⊢[PRAAx] capped coeff G two (pairT K P) := by
  have total := positive_congr (sub_congr (.eqRefl _) (coeff_energy K P G hg h).eqSymm) cost
  unfold capped
  ipra_enter [hi] with [total] using [subst_positive,subst_qsub,subst_naturalPoint,subst_inner]
  ipra_scope i sh Δ
  refine radius_of_square _ two _ ?_ (by ipra_le!)
  refine positive_congr ?_ (positive_add _ _ total (summand coeff _ (pairT (sh K) (sh P)) i hi))
  ipra_gauss_eq

#print axioms summand
#print axioms coeff_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
