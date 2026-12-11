import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCyclicFourierShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerPeriodizedSpectrum

/-! A shifted Fejér convolution as a finite sum of original Fourier
coefficients and complementary root samples. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerShiftedSpectrum

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterAdditiveGram (gram_row)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootConjugateComplement (innerProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianRationalCyclicShift (shiftedBody shifted_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (column columnBody columnFirst columnSumBody column_sum_at)
open GaussianRationalHorner (qmul subst_qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRiemannRefinement (weight subst_weight weight_bound)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open QSumTactics (qsum_distance_bounded)
open TwistThetaCyclicFourierShift (coefficient subst_coefficient coefficient_shift shiftPhase subst_shiftPhase)
open TwistThetaFejerApproximation (convolution)
open TwistThetaFejerMean (energy_pair_at)
open TwistThetaFejerPeriodizedSpectrum (pairFrequency subst_pairFrequency)
open TwistThetaFejerWeightedSpectrum (matrix matrix_at convolution_by_pairs)
open TwistThetaPeriodizedFourierFold (mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem column_row (f : PTm 2) (p P M x t r s B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (small : Γ ⊢[PRAAx] le M P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (hr : Γ ⊢[PRAAx] lt r P)
    (amplitudes : Γ ⊢[PRAAx] summandsBounded f P x B one) :
    Γ ⊢[PRAAx] distanceBounded (inst3 (matrix f) r t (TwistThetaFejerWeightedSpectrum.data p P M x))
      (inst2 (TwistThetaCyclicFourierShift.body f) r (TwistThetaCyclicFourierShift.data p P (pairFrequency P M t) x))
      (B*innerProductBudget) (unit s) := by
  let a := quo t M
  let b := rem t M
  let j := pairFrequency P M t
  let z := inst2 f r x
  have hb : Γ ⊢[PRAAx] lt b P := le_trans (div_mod_at (x := t) (Common.pos_of_one_le hM)).andE₂ small
  have gram := gram_row p P a b r s hP hb hp
  have modeAt := CharacterAdditiveCycleCancellation.row_at (Γ := Γ) p P j r
  have phase := distance_congr (energy_pair_at p P M r t).eqSymm modeAt (.eqRefl _) (.eqRefl _) gram
  have lhs := matrix_at (Γ := Γ) f p P M x r t
  have rhs := (TwistThetaCyclicFourierShift.row_at (Γ := Γ) f p P j x r).eqTrans (qmul_commutative (mode p P j r) z)
  exact distance_congr lhs.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive s) (summand_bound_at f P x B one r amplitudes hr) phase)

private theorem weighted_column (f : PTm 2) (p P M x t s B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (small : Γ ⊢[PRAAx] le M P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (amplitudes : Γ ⊢[PRAAx] summandsBounded f P x B one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (weight one one P) (column (matrix f) t P (TwistThetaFejerWeightedSpectrum.data p P M x)))
      (coefficient f p P (pairFrequency P M t) x) (B*innerProductBudget) (unit s) := by
  let A := B*innerProductBudget
  let z := TwistThetaFejerWeightedSpectrum.data p P M x
  let y := TwistThetaCyclicFourierShift.data p P (pairFrequency P M t) x
  have hU := unit_positive (Γ := Γ) s
  have cols : Γ ⊢[PRAAx] distanceBounded (column (matrix f) t P z)
      (sum (TwistThetaCyclicFourierShift.body f) P y) (P*A) (unit s) := by
    unfold column
    apply qsum_distance_bounded _ _ _ _ _ _ _ hU
    ipra_enter [hr] with [hP, hM, small, hp, amplitudes] using [z, y, A, Syn.shift, subst_pairT,
      TwistThetaFejerWeightedSpectrum.subst_data, TwistThetaCyclicFourierShift.subst_data, subst_pairFrequency,
      phasePrecisionFloor, subst_unit, innerProductBudget,
      CharacterRootConjugateComplement.conjugateBudget, cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
      CharacterRootComplement.complementProductBudget, CharacterRootPhaseCutoffs.productBudget, PTm.subst_mul,
      subst_summandsBounded]
    ipra_scope r sh Δ
    let D := TwistThetaFejerWeightedSpectrum.data (sh p) (sh P) (sh M) (sh x)
    have left := congrInst3 (Γ := Δ) (matrix f) (.eqRefl r) (fst_pair (sh t) D) (snd_pair (sh t) D)
    exact distance_congr left.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (column_row f (sh p) (sh P) (sh M) (sh x) (sh t) r (sh s) (sh B) hP hM small hp hr amplitudes)
  have hW := positive_product (Γ := Γ) one P (le_refl one) hP
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hW hU) hU (le_of_eq_add (d := zero) (by unfold A; ipra_ring))
    (distance_mul_left hW hU (weight_bound one one P (le_refl one) hP) cols)

private theorem translated_amplitudes (f : PTm 2) (P a x B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (amplitudes : Γ ⊢[PRAAx] summandsBounded f P x B one) :
    Γ ⊢[PRAAx] summandsBounded (shiftedBody f) P (GaussianRationalCyclicShift.data P a x) B one := by
  unfold summandsBounded
  ipra_enter [_live] with [hP, amplitudes] using [subst_summandsBounded, GaussianRationalCyclicShift.subst_data]
  ipra_scope r sh Δ
  have hr : Δ ⊢[PRAAx] lt (rem (sh a+r) (sh P)) (sh P) := (div_mod_at (Common.pos_of_one_le hP)).andE₂
  exact bound_congr (shifted_at f (sh P) (sh a) (sh x) r).eqSymm (.eqRefl _) (.eqRefl _)
    (summand_bound_at f (sh P) (sh x) (sh B) one _ amplitudes hr)

def synthesisData (p P M a x : PTm n) : PTm n := pairVector 4 ![p,P,M,a,x]
ipra_subst synthesisData [pairVector, subst_pairT]

def pairTerm (f : PTm 2) : PTm 6 :=
  let j := pairFrequency (var 2) (var 3) (var 0)
  qmul (shiftPhase (var 1) (var 2) j (var 4)) (coefficient f (var 1) (var 2) j (var 5))

def pairBody (f : PTm 2) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 4 (var 1))) (pairTerm f)

theorem pair_at (f : PTm 2) (p P M a x t : PTm n) : Γ ⊢[PRAAx]
    inst2 (pairBody f) t (synthesisData p P M a x) ≐
      qmul (shiftPhase p P (pairFrequency P M t) a) (coefficient f p P (pairFrequency P M t) x) := by
  simpa [inst2, pairBody, synthesisData, pairTerm] using subst_pairVector_eq (Γ := Γ) (pairTerm f) t ![p,P,M,a,x]

def synthesis (f : PTm 2) (p P M a x : PTm n) : PTm n :=
  qmul (weight one one M) (sum (pairBody f) (M*M) (synthesisData p P M a x))

/-- The shifted convolution is approximated by the finite synthesis
of the original modular Fourier coefficients at its mode pairs. -/
theorem convolution_shifted_synthesis (f : PTm 2) (p P M a x s B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (small : Γ ⊢[PRAAx] le M P)
    (ha : Γ ⊢[PRAAx] le a P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (amplitudes : Γ ⊢[PRAAx] summandsBounded f P x B one) :
    Γ ⊢[PRAAx] distanceBounded (convolution (shiftedBody f) p P M (GaussianRationalCyclicShift.data P a x))
      (synthesis f p P M a x) (M*(B*innerProductBudget+B*cyclicProductBudget)) (unit s) := by
  let F := shiftedBody f
  let X := GaussianRationalCyclicShift.data P a x
  let z := TwistThetaFejerWeightedSpectrum.data p P M X
  let g := columnSumBody (matrix F)
  let w := weight one one P
  let W := weight one one M
  let E := B*innerProductBudget+B*cyclicProductBudget
  have hU := unit_positive (Γ := Γ) s
  have hW := positive_product (Γ := Γ) one M (le_refl one) hM
  have rows : Γ ⊢[PRAAx] distanceBounded (sum (multiplyBody g) (M*M) (pairT w (pairT P z)))
      (sum (pairBody f) (M*M) (synthesisData p P M a x)) ((M*M)*E) (unit s) := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hU
    ipra_enter [_live] with [hP, hM, small, ha, hp, amplitudes] using [X, z, w, E, Syn.shift, subst_pairT,
      TwistThetaFejerWeightedSpectrum.subst_data, subst_synthesisData, GaussianRationalCyclicShift.subst_data,
      subst_weight, subst_unit, phasePrecisionFloor, innerProductBudget, CharacterRootConjugateComplement.conjugateBudget,
      cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget, CharacterRootComplement.complementProductBudget,
      CharacterRootPhaseCutoffs.productBudget, PTm.subst_mul, PTm.subst_add, subst_summandsBounded]
    ipra_scope t sh Δ
    let y := GaussianRationalCyclicShift.data (sh P) (sh a) (sh x)
    let d := TwistThetaFejerWeightedSpectrum.data (sh p) (sh P) (sh M) y
    have first := weighted_column F (sh p) (sh P) (sh M) y t (sh s) (sh B) hP hM small hp
      (translated_amplitudes f (sh P) (sh a) (sh x) (sh B) hP amplitudes)
    have second := coefficient_shift f (sh p) (sh P) (pairFrequency (sh P) (sh M) t) (sh a) (sh x) (sh s) (sh B)
      hP ha hp amplitudes
    have left := (multiply_body_at (Γ := Δ) g (weight one one (sh P)) t (pairT (sh P) d)).eqTrans
      (qmul_congr (.eqRefl _) (column_sum_at (matrix F) t (sh P) d))
    exact distance_congr left.eqSymm (pair_at f (sh p) (sh P) (sh M) (sh a) (sh x) t).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ (unit_positive (sh s)) first second)
  have normalize : Γ ⊢[PRAAx] qmul w (qmul W (columnFirst (matrix F) P (M*M) z)) ≐
      qmul W (sum (multiplyBody g) (M*M) (pairT w (pairT P z))) :=
    ((qmul_associative w W _).eqSymm.eqTrans (qmul_congr (qmul_commutative w W) (.eqRefl _))).eqTrans
      ((qmul_associative W w _).eqTrans (qmul_congr (.eqRefl _) (sum_multiply g w (M*M) (pairT P z)).eqSymm))
  have unfoldSource := (convolution_by_pairs (Γ := Γ) F p P M X hM).eqTrans normalize
  have scaled := distance_mul_left hW hU (weight_bound one one M (le_refl one) hM) rows
  exact distance_congr unfoldSource.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hW hU) hU (le_of_eq_add (d := zero) (by unfold E; ipra_ring)) scaled)

#print axioms convolution_shifted_synthesis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerShiftedSpectrum
