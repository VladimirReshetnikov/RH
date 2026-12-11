import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddFejerContinuity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerShiftedSpectrum

/-! At every residue of a single period grid, synthesize the original
odd Gaussian row from its finite modular Fourier coefficients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFejerShift

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEuclideanDistanceName (fraction)
open GaussianFourierOddPeriodization (period periodBody period_at subst_period)
open GaussianFourierOddPeriodizationTail (clockCost subst_clockCost)
open GaussianRationalCyclicShift (shiftedBody shifted_at)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianUniformFiniteSumBound (summandsBounded)
open MetricTactics (bounded_difference_same)
open RationalArgmin (rationalLE)
open TwistThetaFejerApproximation (rowControls convolution convolution_approximation)
open TwistThetaFejerCyclicSupport (farWeightNumerator subst_farWeightNumerator)
open TwistThetaFejerFixedHeadPayment (convolution_paid)
open TwistThetaFejerGridMass (realKernelBody real_kernel_at)
open TwistThetaFejerShiftedSpectrum (synthesis convolution_shifted_synthesis)
open TwistThetaGaussParseval (gramBudget)
open TwistThetaGaussianPeriodizedFejer (phaseBudget subst_phaseBudget)
open TwistThetaOddFejerContinuity (long_period_bound shifted_alternative)
open TwistThetaOddFejerFunding (headRadius localClock collarCharge subst_headRadius subst_localClock subst_collarCharge
  phaseClock phase_funded_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem controlled_row (p q s t P M c d N L H a r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] le one c)
    (hd : Γ ⊢[PRAAx] le one d) (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] lt a P) (hr : Γ ⊢[PRAAx] lt r P)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H)
    (hour : Γ ⊢[PRAAx] le (clockCost c (N+L)) (unit q))
    (collar : Γ ⊢[PRAAx] le (collarCharge c d N*unit t) H)
    (clock : Γ ⊢[PRAAx] le (localClock t N) (unit q))
    (tail : Γ ⊢[PRAAx] le (num 108*(d*d)*unit t) ((c*c)*N)) :
    let x := GaussianFourierOddPeriodization.data q c d P (N+L)
    let v := period q c d P (N+L) a
    let w := inst2 (shiftedBody periodBody) r (GaussianRationalCyclicShift.data P a x)
    Γ ⊢[PRAAx] distanceBounded w v (two*headRadius N d) one ⋏
      (distanceBounded w v (num 3) (unit t) ⋎
        rationalLE (inst2 realKernelBody r (TwistThetaFejerGridMass.data p P M)) (fraction (farWeightNumerator H) M)) := by
  intro x v w
  let b := rem (a+r) P
  have hb : Γ ⊢[PRAAx] le b P := le_of_lt (div_mod_at (Common.pos_of_one_le hP)).andE₂
  have read := (shifted_at (Γ := Γ) periodBody P a x r).eqTrans (period_at q c d P (N+L) b)
  have bound := bounded_difference_same (le_refl one) (long_period_bound q c d P b N L hP hc hd hN hb hour)
    (long_period_bound q c d P a N L hP hc hd hN (le_of_lt ha) hour)
  refine .andI (distance_congr read.eqSymm (.eqRefl _) (by ipra_ring) (.eqRefl _) bound) ?_
  ipra_rcases shifted_alternative p q s t P M c d N L H a r hP hM hc hd hN hH ha hr budget hour collar clock tail
    as close | far
  · exact .orI₁ (distance_congr read.wk.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) close)
  · exact .orI₂ (RationalArgmin.rationalLE_congr (real_kernel_at p P M r).eqSymm (.eqRefl _) far)

theorem convolution_paid_at (p q s t P M c d N L H a : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] le one c)
    (hd : Γ ⊢[PRAAx] le one d) (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] lt a P) (size : Γ ⊢[PRAAx] le M P) (sep : Γ ⊢[PRAAx] le (separationPrecision P) s)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H)
    (hour : Γ ⊢[PRAAx] le (clockCost c (N+L)) (unit q))
    (collar : Γ ⊢[PRAAx] le (collarCharge c d N*unit t) H)
    (clock : Γ ⊢[PRAAx] le (localClock t N) (unit q))
    (tail : Γ ⊢[PRAAx] le (num 108*(d*d)*unit t) ((c*c)*N))
    (far : Γ ⊢[PRAAx] le (farWeightNumerator H*(two*headRadius N d)*unit t) M)
    (mass : Γ ⊢[PRAAx] le (headRadius N d*((M*M)*gramBudget P)*unit t) (unit s)) :
    let x := GaussianFourierOddPeriodization.data q c d P (N+L)
    Γ ⊢[PRAAx] distanceBounded (convolution (shiftedBody periodBody) p P M (GaussianRationalCyclicShift.data P a x))
      (period q c d P (N+L) a) (num 8) (unit t) := by
  intro x
  let f := shiftedBody periodBody
  let y := GaussianRationalCyclicShift.data P a x
  let v := period q c d P (N+L) a
  let A := headRadius N d
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos with [hN] using [A, headRadius]
  have controls : Γ ⊢[PRAAx] rowControls f p P M y v (num 3) (unit t) (two*A) one (farWeightNumerator H) M := by
    ipra_enter [hr] with [hP, hM, hc, hd, hN, hH, ha, budget, hour, collar, clock, tail] using
      [x, y, v, A, Syn.shift, subst_phaseBudget, GaussianRationalCyclicShift.subst_data,
        GaussianFourierOddPeriodization.subst_data, subst_period, TwistThetaFejerGridMass.subst_data,
        subst_clockCost, subst_unit, subst_headRadius, subst_localClock, subst_collarCharge, subst_farWeightNumerator,
        PTm.subst_mul, PTm.subst_add]
    ipra_scope r sh Δ
    exact controlled_row (Γ := Δ) (sh p) (sh q) (sh s) (sh t) (sh P) (sh M) (sh c) (sh d) (sh N) (sh L)
      (sh H) (sh a) r hP hM hc hd hN hH ha hr budget hour collar clock tail
  have raw := convolution_approximation f p P M y v s (num 3) (unit t) (two*A) one (farWeightNumerator H) M A one
    hP hM size sep budget.andE₁ (unit_positive t) (le_refl one) hM (le_refl one) (sum_canonical _ _ _)
    (long_period_bound q c d P a N L hP hc hd hN (le_of_lt ha) hour) controls
  exact convolution_paid _ _ s t P M H A (num 3) (unit t) hP hM hA (unit_positive t) (le_refl _) far mass raw

/-- The same clock and same finite mode count recover every residue.
The original odd periodization retains its entire `N+L` rows. -/
theorem synthesis_at (p q t P M c d N L H a : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] le one c)
    (hd : Γ ⊢[PRAAx] le one d) (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] lt a P) (size : Γ ⊢[PRAAx] le M P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock t P M H (headRadius N d))) p)
    (hour : Γ ⊢[PRAAx] le (clockCost c (N+L)) (unit q))
    (collar : Γ ⊢[PRAAx] le (collarCharge c d N*unit t) H)
    (clock : Γ ⊢[PRAAx] le (localClock t N) (unit q))
    (tail : Γ ⊢[PRAAx] le (num 108*(d*d)*unit t) ((c*c)*N))
    (far : Γ ⊢[PRAAx] le (farWeightNumerator H*(two*headRadius N d)*unit t) M) :
    Γ ⊢[PRAAx] distanceBounded (period q c d P (N+L) a)
      (synthesis periodBody p P M a (GaussianFourierOddPeriodization.data q c d P (N+L))) (num 9) (unit t) := by
  let A := headRadius N d
  let s := phaseClock t P M H A
  let x := GaussianFourierOddPeriodization.data q c d P (N+L)
  ipra_rcases phase_funded_at p t P M H A hp as ⟨budget, sep, mass, pairs⟩
  have near := convolution_paid_at p q s t P M c d N L H a hP hM hc hd hN hH ha size sep budget
    hour collar clock tail far mass
  have amplitudes : Γ ⊢[PRAAx] summandsBounded periodBody P x A one := by
    unfold summandsBounded
    ipra_enter [hr] with [hP, hc, hd, hN, hour] using [x, A, Syn.shift, GaussianFourierOddPeriodization.subst_data,
      subst_headRadius, subst_clockCost, subst_unit, PTm.subst_add]
    ipra_scope r sh Δ
    exact bound_congr (period_at (sh q) (sh c) (sh d) (sh P) (sh N+sh L) r).eqSymm (.eqRefl _) (.eqRefl _)
      (long_period_bound (sh q) (sh c) (sh d) (sh P) r (sh N) (sh L) hP hc hd hN (le_of_lt hr) hour)
  have raw := convolution_shifted_synthesis periodBody p P M a x s A hP hM size (le_of_lt ha) hp amplitudes
  have paid := distance_radius_mono _ _ _ _ one (unit t) (unit_positive s) (unit_positive t)
    (le_congr (.eqRefl _) (one_mul _).eqSymm pairs) raw
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive t) (distance_symmetric _ _ _ _ (unit_positive t) near) paid)

#print axioms convolution_paid_at
#print axioms synthesis_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFejerShift
