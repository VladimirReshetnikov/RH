import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaShiftedGaussianFejer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddFejerFunding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerShiftedSpectrum

/-! The translated finite even Gaussian has the same local cost as
the unshifted seam. Only a fixed head controls the uniform modulus. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenFejerShift

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianFourierPeriodization (period periodBody period_at subst_period subst_data)
open GaussianFourierPeriodizationContinuity (period_canonical)
open GaussianRationalCyclicShift (shiftedBody shifted_at)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianUniformFiniteSumBound (summandsBounded)
open TwistThetaFejerApproximation (rowControls convolution_approximation)
open TwistThetaFejerCyclicSupport (farWeightNumerator subst_farWeightNumerator)
open TwistThetaFejerFixedHead (headNorm nearNumerator nearDenominator subst_headNorm subst_nearNumerator
  subst_nearDenominator long_period_bound transfer_row)
open TwistThetaFejerFixedHeadPayment (convolution_paid local_payment)
open TwistThetaFejerShiftedSpectrum (synthesis convolution_shifted_synthesis)
open TwistThetaGaussianPeriodizedFejer (subst_phaseBudget localDenominator)
open TwistThetaOddFejerFunding (phaseClock phase_funded_at)
open TwistThetaShiftedGaussianFejer (shifted_alternative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem synthesis_at (p q t P M c d N L H a : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] le one c)
    (hd : Γ ⊢[PRAAx] le one d) (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] lt a P) (size : Γ ⊢[PRAAx] le M P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock t P M H (headNorm N d))) p)
    (hour : Γ ⊢[PRAAx] le (two*c*((N+L)*(N+L))) (unit q))
    (collar : Γ ⊢[PRAAx] le (num 32*c*N*N*unit t) H)
    (clock : Γ ⊢[PRAAx] le (num 28*N*unit t) (unit q))
    (tail : Γ ⊢[PRAAx] le (num 32*d*unit t) (c*N))
    (far : Γ ⊢[PRAAx] le (farWeightNumerator H*(two*headNorm N d)*unit t) M) :
    Γ ⊢[PRAAx] distanceBounded (period q c d P (N+L) a)
      (synthesis periodBody p P M a (GaussianFourierPeriodization.data q c d P (N+L))) (num 9) (unit t) := by
  let A := headNorm N d
  let B := nearDenominator q c d N H
  let E := nearNumerator q c d N H
  let s := phaseClock t P M H A
  let x := GaussianFourierPeriodization.data q c d P (N+L)
  let y := GaussianRationalCyclicShift.data P a x
  let v := period q c d P (N+L) a
  let f := shiftedBody periodBody
  have hB : Γ ⊢[PRAAx] le one B := by
    ipra_pos with [hc, hd, hN, hH, unit_positive q] using [B, nearDenominator, localDenominator]
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos with [hN] using [A, headNorm]
  ipra_rcases phase_funded_at p t P M H A hp as ⟨budget, sep, mass, pairs⟩
  have controls : Γ ⊢[PRAAx] rowControls f p P M y v E B (two*A) one (farWeightNumerator H) M := by
    ipra_enter [hr] with [hP, hM, hc, hd, hN, hH, ha, budget, hour] using
      [x, y, v, A, B, E, Syn.shift, GaussianRationalCyclicShift.subst_data, subst_data, subst_period,
        TwistThetaFejerGridMass.subst_data, subst_phaseBudget, subst_unit, subst_headNorm,
        subst_nearNumerator, subst_nearDenominator, subst_farWeightNumerator]
    ipra_scope r sh Δ shifting [p, q, P, M, c, d, N, L, H, a]
    let b := rem (a'+r) P'
    let z := GaussianFourierPeriodization.data q' c' d' P' (N'+L')
    have hb : Δ ⊢[PRAAx] le b P' := le_of_lt (div_mod_at (Common.pos_of_one_le hP)).andE₂
    have read := (shifted_at (Γ := Δ) periodBody P' a' z r).eqTrans (period_at q' c' d' P' (N'+L') b)
    exact transfer_row p' q' P' M' c' d' N' L' H' r a' b _ hP hc hd hN hH (le_of_lt ha) hb read
      (shifted_alternative p' q' (sh s) P' M' c' d' N' H' a' r hP hM hd hH ha hr budget) hour
  have raw := convolution_approximation f p P M y v s E B (two*A) one (farWeightNumerator H) M A one
    hP hM size sep budget.andE₁ hB (le_refl one) hM (le_refl one) (period_canonical _ _ _ _ _ _)
    (long_period_bound q c d P a N L hP hc hd hN (le_of_lt ha) hour) controls
  have near := convolution_paid _ _ s t P M H A E B hP hM hA hB
    (local_payment q t c d N H hd collar clock tail) far mass raw
  have amplitudes : Γ ⊢[PRAAx] summandsBounded periodBody P x A one := by
    unfold summandsBounded
    ipra_enter [hr] with [hP, hc, hd, hN, hour] using [x, A, Syn.shift, subst_data, subst_headNorm, subst_unit]
    ipra_scope r sh Δ shifting [q, P, c, d, N, L]
    exact bound_congr (period_at q' c' d' P' (N'+L') r).eqSymm (.eqRefl _) (.eqRefl _)
      (long_period_bound q' c' d' P' r N' L' hP hc hd hN (le_of_lt hr) hour)
  have modes := convolution_shifted_synthesis periodBody p P M a x s A hP hM size (le_of_lt ha) hp amplitudes
  have paid := distance_radius_mono _ _ _ _ one (unit t) (unit_positive s) (unit_positive t)
    (le_congr (.eqRefl _) (one_mul _).eqSymm pairs) modes
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive t) (distance_symmetric _ _ _ _ (unit_positive t) near) paid)

#print axioms synthesis_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenFejerShift
