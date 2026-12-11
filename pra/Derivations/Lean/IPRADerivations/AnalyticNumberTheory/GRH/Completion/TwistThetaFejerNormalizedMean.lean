import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialRealPart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerMean
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerNativeFar

/-! The mean of the actual normalized Fejér grid weights is one up to
an explicit rational error from the sampled additive Gram entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerNormalizedMean

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterAdditiveCycleCancellation (row_at)
open CharacterAdditivePrefixCancellation (prefixSum)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialRealPart (conjugate_product)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFejerKernel (normalizedSquare)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFrequencyEnergy (energy energyBody energy_at)
open GaussianRationalHorner (positive_product qmul subst_qmul)
open GaussianRationalMetric (distanceBounded subst_qnormSq)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product natural_point_mul)
open GaussianRationalReciprocal (qone)
open GaussianRationalRiemannRefinement (weight subst_weight weight_bound weight_repetition)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed subst_embed embed_from_representation embed_canonical embed_multiply)
open TwistThetaFejerMean (modeSum modeBody mode_at fejer_mean_energy)
open TwistThetaFejerNativeFar (nativeKernel)
open TwistThetaGaussParseval (gramBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mode_as_prefix (p P M k : PTm n) : Γ ⊢[PRAAx] modeSum p P M k ≐ prefixSum p P k M := by
  unfold modeSum prefixSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  let sh (u : PTm n) := Syn.shift u
  let a : PTm (n+1) := var 0
  let Δ := lt a (sh M) :: Γ.map Fm.shift
  have rows : Δ ⊢[PRAAx] inst2 modeBody a (pairT (pairT (sh k) (sh M)) (pairT (sh p) (sh P))) ≐
      inst2 CharacterAdditiveCycleCancellation.body a (CharacterAdditiveCycleCancellation.data (sh p) (sh P) (sh k)) := by
    have commute : Δ ⊢[PRAAx] rootSample (sh p) (sh P) (rem (a*sh k) (sh P)) ≐
        rootSample (sh p) (sh P) (rem (sh k*a) (sh P)) := by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with
        [.eqRefl _, .eqRefl _, congrAp2 remF (mul_comm a (sh k)) (.eqRefl _)] using [subst_rootSample]
    exact (mode_at (sh p) (sh P) (sh M) (sh k) a).eqTrans (commute.eqTrans (row_at (sh p) (sh P) (sh k) a).eqSymm)
  exact .allI (.impI (by simpa only [Δ, a, sh, Syn.shift, subst_pairT, CharacterAdditiveCycleCancellation.subst_data] using rows))

theorem unit_weight (M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] embed (fraction one M) ≐ weight one one M := by
  unfold weight
  have rep := GaussianRationalHorner.ofGaussian_represents (Γ := Γ)
    (ComplexLogarithmRemainder.scale one ComplexLogarithmRemainder.oneCode) (one*M)
    (positive_product _ _ (le_refl one) hM)
  refine GaussianRationalHorner.canonical_unique _ _ _ M (embed_canonical _)
    (GaussianRationalHorner.ofGaussian_canonical _ _ (positive_product _ _ (le_refl one) hM)) hM
    (embed_from_representation _ _ _ (fraction_represents one M hM))
    (GaussianRationalHorner.represents_congr (.eqRefl _) ?_ (one_mul M) rep)
  apply GaussianRootAlgebra.equal_of_values <;>
    simp only [RationalGaussianEmbedding.native, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
      GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one, ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat] <;> ipra_simps <;> ring

private theorem normalize_diagonal (M P : PTm n) (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] qmul (weight one one (M*P))
      (GaussianRationalNaturalScale.natScale M (naturalPoint P)) ≐ qone := by
  have hOne : Γ ⊢[PRAAx] weight one one one ≐ qone :=
    (unit_weight one (le_refl one)).eqSymm.eqTrans RationalGaussianEmbedding.embed_one
  exact (qmul_congr (.eqRefl _) ((natScale_as_product M (naturalPoint P)).eqTrans (natural_point_mul M P))).eqTrans
    ((qmul_congr (by ipra_congr (weight one one (var 0) : PTm 1) with [(Common.mul_one_right _).eqSymm]) (.eqRefl _)).eqTrans
      ((weight_repetition one one (M*P) one (le_refl one) (positive_product _ _ hM hP) (le_refl one)).eqTrans hOne))

/-- The original quadratic energy divided by its diagonal mass. -/
def normalizedMass (p P M : PTm n) : PTm n :=
  qmul (weight one one (M*P)) (energy modeBody P M (pairT p P))

theorem normalized_mass_mean (p P M s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (small : Γ ⊢[PRAAx] le M P)
    (hs : Γ ⊢[PRAAx] le (separationPrecision P) s) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (normalizedMass p P M) qone
      ((M*M)*gramBudget P) ((M*P)*unit s) := by
  let hMP := positive_product (Γ := Γ) M P hM hP
  have scaled := distance_mul_left (positive_product _ _ (le_refl one) hMP) (unit_positive s)
    (weight_bound one one (M*P) (le_refl one) hMP) (fejer_mean_energy p P M s hP hM small hs hp)
  exact distance_congr (.eqRefl _) (normalize_diagonal M P hM hP) (one_mul _)
    (congrMul (one_mul _) (.eqRefl _)) scaled

/-- Each actual real kernel weight is the corresponding normalized
complex energy row. -/
theorem native_kernel_energy (p P M k : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] embed (nativeKernel p P M k) ≐
      qmul (weight one one M) (inst2 (energyBody modeBody) k (pairT M (pairT p P))) := by
  let S := prefixSum p P k M
  unfold nativeKernel normalizedSquare
  exact (embed_multiply _ _).eqTrans
    (qmul_congr (unit_weight M hM)
      ((conjugate_product S).eqSymm.eqTrans
        ((qmul_congr (mode_as_prefix p P M k).eqSymm (point_congr (mode_as_prefix p P M k).eqSymm)).eqTrans
          (energy_at modeBody M k (pairT p P)).eqSymm)))

#print axioms normalized_mass_mean
#print axioms native_kernel_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerNormalizedMean
