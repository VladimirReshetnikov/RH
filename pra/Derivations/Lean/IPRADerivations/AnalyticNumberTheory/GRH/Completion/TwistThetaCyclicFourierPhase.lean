import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenFourierPhase
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianCyclicAngleAxis

/-! The existing additive root sample and the named imaginary Fourier
phase use the same π argument. Their actual internal clocks may differ. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCyclicFourierPhase

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (eval_im_code eval_re_code scale)
open GaussianArctangentCayleyValues (imaginaryCode)
open GaussianArctangentDivisionAngles (quarterNumerator quarterDenominator)
open GaussianArctangentExponentialPeriod (twiceF twiceData fullTurnF fullTurnData fullTurnRadius)
open GaussianBoundedConstantProductName (clock sample_at)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianCyclicAngleAxis (full_turn_represents)
open GaussianCyclicExponentialRoots (angleF angleData angle_at angle_input rootF rootData)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianExponentialReference (add_sample)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierDriftFactorization (point_scale)
open GaussianFourierPhasePoint (point native point_bound subst_point)
open GaussianNameEquivalence (crossEquivalent point_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (canonical_congr canonical_unique ofGaussian_canonical ofGaussian_represents
  positive_product qadd_canonical qmul represents_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootAlgebra (equal equal_of_values im_scale re_scale)
open GaussianSineProductImaginaryLogDerivative (axisNumerator)
open GaussianSignedNameExponentialOrder (constant_input)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaPiFrozenArgument (frozen frozen_readback piF scaleF scaleRadius scaledData scaled_input subst_scaledData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem positive_phase_bound (r m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r m) :
    Γ ⊢[PRAAx] bounded (point false (two*r) m) two one :=
  point_bound false (two*r) m two one hm (le_refl one) (le_congr (one_mul _).eqSymm (.eqRefl _) (mul_le_mul_left two hr))

private theorem full_turn_at (p x : PTm n) :
    let h := exponent two (exponent two p)
    Γ ⊢[PRAAx] ap2 fullTurnF p (fullTurnData x) ≐ frozen h (point false two one) := by
  intro h
  let G := piNumerator h
  let H := piDenominator h
  let Z := ap2 fullTurnF p (fullTurnData x)
  let W := point false (two*G) H
  have hH := (pi_guard (Γ := Γ) h).andE₁
  have e : Γ ⊢[PRAAx] num 4*quarterNumerator h ≐ two*G := by
    unfold G piNumerator quarterNumerator GaussianArctangentExponentialPrefix.total BaselQuadrature.Q
    ipra_ring
  have numerator : Γ ⊢[PRAAx] equal (scale (num 4*quarterNumerator h) imaginaryCode) (native false (two*G)) := by
    apply equal_of_values
    · simp [re_scale, imaginaryCode, native, axisNumerator, eval_re_code, ZT.toZ_ofNat]
    · simpa only [im_scale, imaginaryCode, native, axisNumerator, eval_im_code, ZT.toZ_ofNat,
        Q.mk_one, map_one, _root_.mul_one, Bool.false_eq_true, if_false] using natEq e
  have can := canonical_congr (add_sample (Γ := Γ) twiceF twiceF (twiceData x) (twiceData x) p) (qadd_canonical _ _)
  have left : Γ ⊢[PRAAx] Z ≐ W :=
    canonical_unique _ _ _ H can (ofGaussian_canonical _ _ hH) hH
      (represents_congr (.eqRefl Z) numerator (.eqRefl H) (full_turn_represents p x)) (ofGaussian_represents _ _ hH)
  have read : Γ ⊢[PRAAx] point false (two*G) (one*H) ≐ W := by
    ipra_congr (point false (var 0) (var 1) : PTm 2) with [.eqRefl (two*G), one_mul H]
  have right := (frozen_readback (Γ := Γ) h (point false two one)).eqTrans
    ((qmul_congr (.eqRefl _) (fraction_is_radius_point G H hH).eqSymm).eqTrans
      ((point_scale false two one G H (le_refl one) hH).eqTrans read))
  exact left.eqTrans right.eqSymm

/-- Exact finite readback of the original cyclic angle at its own π
clock, in the same imaginary argument used by the Fourier phase. -/
theorem cyclic_angle_frozen_at (p r m x : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    let h := exponent two (exponent two (clock p one))
    Γ ⊢[PRAAx] ap2 angleF p (angleData r m x) ≐ frozen h (point false (two*r) m) := by
  intro h
  let u : PTm n := point false two one
  let v := GaussianCyclicExponentialRoots.coefficient r m
  let π := ap2 piF h zero
  have product : Γ ⊢[PRAAx] qmul v u ≐ point false (two*r) (one*m) :=
    (qmul_commutative v u).eqTrans (point_scale false two one r m (le_refl one) hm)
  have cancel : Γ ⊢[PRAAx] point false (two*r) (one*m) ≐ point false (two*r) m := by
    ipra_congr (point false (var 0) (var 1) : PTm 2) with [.eqRefl (two*r), one_mul m]
  exact (angle_at p r m x).eqTrans ((qmul_congr (.eqRefl v) (full_turn_at (clock p one) x)).eqTrans
    ((qmul_associative v u π).eqSymm.eqTrans (qmul_congr (product.eqTrans cancel) (.eqRefl π))))

private theorem angle_overlap_at (p q r m x : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r m) :
    Γ ⊢[PRAAx] distanceBounded (ap2 angleF p (angleData r m x))
      (ap2 scaleF q (scaledData two (point false (two*r) m) x)) (unit p+unit q) (unit p*unit q) := by
  let z := point false (two*r) m
  let u := exponent two (clock p one)
  let h := exponent two u
  let j := clock q two
  let H := unit h
  let J := unit j
  let P := unit p
  let Q := unit q
  have hz := positive_phase_bound r m hm hr
  have raw := distance_mul_left_one (positive_product _ _ (unit_positive h) (unit_positive j)) hz
    (point_at piF x h j (GaussianGammaHalfPiName.name_regular x))
  have piData : Γ ⊢[PRAAx] ap2 piF h x ≐ ap2 piF h zero :=
    (GaussianGammaHalfPiName.sample_at h x).eqTrans (GaussianGammaHalfPiName.sample_at h zero).eqSymm
  have left := (cyclic_angle_frozen_at p r m x hm).eqTrans (qmul_congr (.eqRefl z) piData.eqSymm)
  have angle := distance_congr left.eqSymm (sample_at piF q two z x).eqSymm (.eqRefl _) (.eqRefl _) raw
  have far : Γ ⊢[PRAAx] le p u := le_trans (le_add_right p _) (le_add_right _ _)
  have payP : Γ ⊢[PRAAx] le (two*P) H :=
    le_trans (mul_le_mul_left two (dyadic_monotone p u far)) (query_budget two u)
  have payQ : Γ ⊢[PRAAx] le (two*Q) J := query_budget two q
  have budget : Γ ⊢[PRAAx] le ((two*(H+J))*(P*Q)) ((P+Q)*(H*J)) := by
    ipra_le (𝔞 H)*(𝔞 P)*sl payQ + (𝔞 J)*(𝔞 Q)*sl payP
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive h) (unit_positive j))
    (positive_product _ _ (unit_positive p) (unit_positive q)) budget angle

/-- The original additive root name equals the original imaginary
Fourier phase with multiplier `2*r/m`. -/
theorem cyclic_fourier_phase_cross (r m x : PTm n) (h : Γ ⊢[PRAAx] GaussianCyclicExponentialRoots.source r m) :
    Γ ⊢[PRAAx] crossEquivalent rootF (GaussianRadiusExponentialName.nameF scaleF) (rootData r m x)
      (GaussianRadiusExponentialName.data (scaleRadius two x) (scaledData two (point false (two*r) m) x)) := by
  have hz := positive_phase_bound r m h.andE₁ h.andE₂
  have angle : Γ ⊢[PRAAx] crossEquivalent angleF scaleF (angleData r m x) (scaledData two (point false (two*r) m) x) := by
    have hm := h.andE₁
    have hr := h.andE₂
    ipra_enter with [hm, hr] using [crossEquivalent, GaussianCyclicExponentialRoots.subst_angleData, subst_scaledData,
      subst_point, two, one, unit, pw, subst_ap2]
    let sh (u : PTm n) := Syn.shift (Syn.shift u)
    exact angle_overlap_at (var 1) (var 0) (sh r) (sh m) (sh x) hm hr
  exact GaussianExponentialRadiusIndependence.independent_radii_proper angleF scaleF fullTurnRadius (scaleRadius two x)
    (angleData r m x) (scaledData two (point false (two*r) m) x) (angle_input r m x h)
    (scaled_input two (point false (two*r) m) x hz) angle

#print axioms cyclic_angle_frozen_at
#print axioms cyclic_fourier_phase_cross

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCyclicFourierPhase
