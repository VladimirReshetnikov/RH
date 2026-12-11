import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerNormalizedMean

/-! Exact finite grid readback for the normalized sampled Fejér
measure, with its certified distance from unit mass. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerGridMass

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFejerKernel (normalizedSquare)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFrequencyEnergy (energy energyBody)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded subst_qnormSq)
open GaussianRationalReciprocal (qone)
open GaussianRationalRiemannRefinement (weight subst_weight)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (embed subst_embed embed_multiply)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open TwistThetaFejerMean (modeBody)
open TwistThetaFejerNativeFar (nativeKernel)
open TwistThetaFejerNormalizedMean (unit_weight normalizedMass normalized_mass_mean native_kernel_energy)
open TwistThetaGaussParseval (gramBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p P M : PTm n) : PTm n := pairT M (pairT p P)
ipra_subst data

def realKernelBody : PTm 2 := nativeKernel (fstT (sndT (var 1))) (sndT (sndT (var 1))) (fstT (var 1)) (var 0)
def kernelBody : PTm 2 := RationalGaussianRealPart.embedBody realKernelBody

private theorem subst_kernel {i j : ℕ} (σ : Fin i → PTm j) (a b c d : PTm i) :
    Syn.subst σ (nativeKernel a b c d) =
      nativeKernel (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c) (Syn.subst σ d) := by
  simp only [nativeKernel, normalizedSquare, CharacterAdditivePrefixCancellation.prefixSum,
    subst_multiply, subst_fraction, subst_qnormSq, subst_sum, CharacterAdditiveCycleCancellation.subst_data,
    one, PTm.subst_succ, PTm.subst_zero]

theorem real_kernel_at (p P M k : PTm n) : Γ ⊢[PRAAx] inst2 realKernelBody k (data p P M) ≐ nativeKernel p P M k := by
  let x := data p P M
  have hM : Γ ⊢[PRAAx] fstT x ≐ M := by ipra_pair_simp using [x, data]
  have hp : Γ ⊢[PRAAx] fstT (sndT x) ≐ p := by ipra_pair_simp using [x, data]
  have hP : Γ ⊢[PRAAx] sndT (sndT x) ≐ P := by ipra_pair_simp using [x, data]
  change Γ ⊢[PRAAx] inst2 realKernelBody k x ≐ _
  simp only [realKernelBody, inst2, subst_kernel, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (nativeKernel (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hp, hP, hM, .eqRefl k] using [subst_kernel]

theorem kernel_at (p P M k : PTm n) : Γ ⊢[PRAAx] inst2 kernelBody k (data p P M) ≐ embed (nativeKernel p P M k) := by
  simp only [kernelBody, RationalGaussianRealPart.embedBody, inst2, subst_embed]
  change Γ ⊢[PRAAx] embed (inst2 realKernelBody k (data p P M)) ≐ embed (nativeKernel p P M k)
  ipra_congr (embed (var 0) : PTm 1) with [real_kernel_at p P M k] using [subst_embed]

/-- Average of the literal real kernel weights on the period grid. -/
def gridMass (p P M : PTm n) : PTm n := qmul (weight one one P) (sum kernelBody P (data p P M))

private theorem grid_sum (p P M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] sum kernelBody P (data p P M) ≐ qmul (weight one one M) (energy modeBody P M (pairT p P)) := by
  refine (?_ : Γ ⊢[PRAAx] sum kernelBody P (data p P M) ≐
    sum (multiplyBody (energyBody modeBody)) P (pairT (weight one one M) (data p P M))).eqTrans
    (sum_multiply (energyBody modeBody) (weight one one M) P (data p P M))
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] with [hM] using [Syn.shift, subst_data, subst_weight, subst_pairT]
  let sh (u : PTm n) := Syn.shift u
  refine (kernel_at (sh p) (sh P) (sh M) (var 0)).eqTrans ?_
  exact (native_kernel_energy (sh p) (sh P) (sh M) (var 0) hM).eqTrans
    (multiply_body_at (energyBody modeBody) (weight one one (sh M)) (var 0) (data (sh p) (sh P) (sh M))).eqSymm

private theorem weight_product (M P : PTm n) (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] qmul (weight one one P) (weight one one M) ≐ weight one one (M*P) := by
  have frac := (fraction_multiply (Γ := Γ) one P one M hP hM).eqTrans
    (fraction_congr (one_mul _) (mul_comm P M))
  have embedEq : Γ ⊢[PRAAx] embed (multiply (fraction one P) (fraction one M)) ≐ embed (fraction one (M*P)) := by
    ipra_congr (embed (var 0) : PTm 1) with [frac] using [subst_embed]
  exact (qmul_congr (unit_weight P hP).eqSymm (unit_weight M hM).eqSymm).eqTrans
    ((embed_multiply _ _).eqSymm.eqTrans (embedEq.eqTrans (unit_weight (M*P) (positive_product _ _ hM hP))))

theorem grid_mass_as_energy (p P M : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] gridMass p P M ≐ normalizedMass p P M := by
  unfold gridMass normalizedMass
  exact (qmul_congr (.eqRefl _) (grid_sum p P M hM)).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (weight_product M P hM hP) (.eqRefl _)))

theorem grid_mass_mean (p P M s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (small : Γ ⊢[PRAAx] le M P)
    (hs : Γ ⊢[PRAAx] le (separationPrecision P) s) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (gridMass p P M) qone
      ((M*M)*gramBudget P) ((M*P)*unit s) :=
  distance_congr (grid_mass_as_energy p P M hP hM).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (normalized_mass_mean p P M s hP hM small hs hp)

#print axioms grid_mass_as_energy
#print axioms grid_mass_mean

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerGridMass
