import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourPowerMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelDividedDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootAmplitude
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Core.LogicTactics

/-! # Sharp real amplitude of the original left-contour power sample -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPowerAmplitude

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product_one_left bounded_product)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianReciprocalHorner (qmul_associative)
open RetainedHorizontalContourKernel (powerSample)
open ComplexQuarticVariation (weight weight_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem relative_root_bound (p N L S : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S)) :
    Γ ⊢[PRAAx] le (rootWeight p (monus (two*S) L) S N) (rootWeight p (num 13) (num 8) N) := by
  let a := monus (two*S) L
  let R := num 8*S
  have hR : Γ ⊢[PRAAx] le one R := by ipra_pos [hS]
  have inside : Γ ⊢[PRAAx] le L (two*S) := by ipra_le! with [hx]
  have ea : Γ ⊢[PRAAx] le (num 13*S) (num 8*a) := by ipra_le! with [hx, eq_add_of_le inside] using [a]
  exact le_congr (rw_equivalent_exponents p N hS hR (by ipra_alg using [a, R])).eqSymm
    (rw_equivalent_exponents p N hR (by ipra_pos) (by ipra_alg using [R])) (rw_exponent_anti p R N hR hN ea)

/-- An eighth-power test on the rational amplitude scale pays the exact
real weight already stored in the original power sample. -/
theorem scaled_weight_bound (p N L S C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (hscale : Γ ⊢[PRAAx] le (pw N (num 3)*pw D (num 8)) (pw C (num 8))) :
    Γ ⊢[PRAAx] le (D*pw N two*rootWeight p (monus (two*S) L) S N) (C*unit p) := by
  let v := rootWeight p (num 13) (num 8) N
  let U := unit p
  have hv : Γ ⊢[PRAAx] le (pw v (num 8)*pw N (num 13)) (pw U (num 8)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq using [U, unit]) (rw_spec_le p (num 13) (num 8) N (by ipra_pos))
  exact le_trans (mul_le_mul_left (D*pw N two) (relative_root_bound p N L S hN hS hx))
    (PowerCleared.pw_le_cancel (k := num 7)
      (le_congr (by ipra_pow_eq using [v]) (by ipra_pow_eq using [U]) (Common.mul_le_mul hscale hv)))

/-- The original power sample has amplitude bounded by N times the
three-eighths scale, with the existing phase rounding allowance. -/
theorem power_sample_bound (p N L S a b C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (hscale : Γ ⊢[PRAAx] le (pw N (num 3)*pw D (num 8)) (pw C (num 8))) :
    Γ ⊢[PRAAx] bounded (powerSample p N L S a b) (N*C*(unit p+two)) (D*unit p) := by
  let k := monus (two*S) L
  let U := unit p
  let A := pw N (num 3)
  let X := naturalPoint A
  let Q := weight p k S N
  let P := ComplexPhase.sample p N b a S
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have sharp : Γ ⊢[PRAAx] bounded (qmul X Q) (N*C) D := by
    ipra_radius_mono (bounded_product_one_left hU (natural_point_bound A) (weight_bound p k S N))
    exact le_congr (by ipra_pow_eq using [A, k]) (by ipra_pow_eq using [U])
      (mul_le_mul_left N (scaled_weight_bound p N L S C D hN hS hx hscale))
  ipra_bound_congr (bounded_product _ _ _ _ _ _ hD hU sharp (ComplexPhaseMagnitude.sample_bound p N b a S (.andI hN hS)))
  exact (qmul_associative X Q P).eqTrans (natScale_as_product A (qmul Q P)).eqSymm

/-- The upward dyadic enclosure of the three-eighths power uses the
same root search as the actual contour sampler. -/
def ceilingNumerator (j N : PTm n) : PTm n := N*succ (rootWeight j (num 5) (num 8) N)

theorem ceiling_eighth_enclosure (j N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (pw (N*rootWeight j (num 5) (num 8) N) (num 8))
      (pw N (num 3)*pw (unit j) (num 8)) ⋏
      le (pw N (num 3)*pw (unit j) (num 8)) (pw (ceilingNumerator j N) (num 8)) := by
  let b : PTm n := num 8
  let P := unit j
  let w := rootWeight j (num 5) b N
  have lower : Γ ⊢[PRAAx] le (pw w b*pw N (num 5)) (pw P b) :=
    le_congr (.eqRefl _) (by ipra_pow_eq using [b, P, unit]) (rw_spec_le j (num 5) b N (by ipra_pos))
  have upper : Γ ⊢[PRAAx] le (pw P b) (pw (succ w) b*pw N (num 5)) := by
    ipra_rcases lt_or_le w P as hlt | hle with [hN]
    · exact le_of_lt (lt_congr (pw_pow two j b).eqSymm (.eqRefl _) (rw_spec_gt j (num 5) b N hlt))
    · exact le_congr (Common.mul_one_right _) (.eqRefl _)
        (Common.mul_le_mul (pw_le_pw b (le_trans hle (le_succ_self w))) (BlockChain.one_le_pw' hN (num 5)))
  exact .andI (le_congr (by ipra_pow_eq using [b]) (.eqRefl _) (mul_le_mul_left (pw N (num 3)) lower))
    (le_congr (.eqRefl _) (by ipra_pow_eq using [b, ceilingNumerator]) (mul_le_mul_left (pw N (num 3)) upper))

theorem power_sample_against_ceiling (p j N L S a b : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S)) :
    Γ ⊢[PRAAx] bounded (powerSample p N L S a b)
      (N*ceilingNumerator j N*(unit p+two)) (unit j*unit p) :=
  power_sample_bound _ _ _ _ _ _ _ _ hN hS (unit_positive _) hx (ceiling_eighth_enclosure j N hN).andE₂

private theorem smoothing_scale (y h C D : PTm n) (hsmall : Γ ⊢[PRAAx] le (num 8*h) y)
    (hscale : Γ ⊢[PRAAx] le (pw y (num 3)*pw D (num 8)) (pw C (num 8))) :
    Γ ⊢[PRAAx] le (pw (y+h) (num 3)*pw (num 8*D) (num 8)) (pw (num 9*C) (num 8)) := by
  have h3 := pw_le_pw (num 3) (by ipra_le! with [hsmall] : Γ ⊢[PRAAx] le (num 8*(y+h)) (num 9*y))
  have h5 := pw_le_pw (num 5) (by ipra_le! : Γ ⊢[PRAAx] le (num 8 : PTm n) (num 9))
  exact le_trans (le_congr (by ipra_pow_eq) (by ipra_pow_eq)
      (Common.mul_le_mul h3 (mul_le_mul_right (pw D (num 8)) h5)))
    (le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_left (pw (num 9) (num 8)) hscale))

private theorem endpoint_budget (y h H C P : PTm n)
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le y (h*H))
    (hP : Γ ⊢[PRAAx] le (num 8) P) :
    Γ ⊢[PRAAx] le ((y+h+y)*(num 9*C)*(P+two)) ((h*(num 4*H*C))*(num 8*P)) := by
  ipra_le! with [mul_le_mul_left (C*P) hH, mul_le_mul_left (C*P) hsmall,
    mul_le_mul_left C hsmall, mul_le_mul_left (C*y) hP]

/-- The actual high-bin numerator is bounded at the three-eighths
scale. The exact endpoint budgets absorb the phase rounding. -/
theorem numerator_bound (p y h L S a b H C D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p)
    (hscale : Γ ⊢[PRAAx] le (pw y (num 3)*pw D (num 8)) (pw C (num 8))) :
    Γ ⊢[PRAAx] bounded (RetainedKernelDividedDifference.numerator p y h L S a b)
      (h*(num 4*H*C)) D := by
  let Y := y+h
  let P := unit p
  let B := num 8*D
  let A := num 9*C
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos [hD]
  have upperScale := smoothing_scale y h C D hsmall hscale
  have lowerScale : Γ ⊢[PRAAx] le (pw y (num 3)*pw B (num 8)) (pw A (num 8)) :=
    le_trans (mul_le_mul_right (pw B (num 8)) (pw_le_pw (num 3) (le_add_right y h))) upperScale
  have den : Γ ⊢[PRAAx] le one (B*unit p) := by ipra_metric_pos
  have P8 : Γ ⊢[PRAAx] le (num 8) P := le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hp)
  ipra_radius_mono (GaussianMonicResidualRadius.bounded_difference_same_den _ _ _ _ _ den
      (power_sample_bound p Y L S a b A B (le_trans hy (le_add_right _ _)) hS hB hx upperScale)
      (power_sample_bound p y L S a b A B hy hS hB hx lowerScale))
    with [mul_le_mul_left D (endpoint_budget y h H C P hsmall hH P8)] using [Y, A, B]

theorem numerator_bound_at_ceiling (p j y h L S a b H : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p) :
    Γ ⊢[PRAAx] bounded (RetainedKernelDividedDifference.numerator p y h L S a b)
      (h*(num 4*H*ceilingNumerator j y)) (unit j) :=
  numerator_bound _ _ _ _ _ _ _ _ _ _ hy hS (unit_positive j) hx hsmall hH hp
    (ceiling_eighth_enclosure j y hy).andE₂

/-- The three-eighths cap follows from the literal left mark index on
every refinement of the selected rectangle mesh. -/
theorem refined_left_abscissa_cap (N Q A a : PTm n) (ha : Γ ⊢[PRAAx] le a N) :
    let L := A*RetainedRectangleRootSelection.leftNumerator N Q a
    let S := A*RetainedRectangleRootSelection.meshDenominator N Q
    Γ ⊢[PRAAx] le (num 8*L) (num 3*S) := by
  ipra_le! with [mul_le_mul_left (A*Q) ha]
    using [RetainedRectangleRootSelection.leftNumerator, RetainedRectangleRootSelection.meshDenominator]

/-- The high-bin hypothesis of the original left kernel receiver holds
at the literal refined abscissa, evaluated on either signed ordinate. -/
theorem refined_numerator_bound_at_ceiling (p j y h N Q A a u v H : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) (hA : Γ ⊢[PRAAx] le one A)
    (ha : Γ ⊢[PRAAx] le a N)
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p) :
    let L := A*RetainedRectangleRootSelection.leftNumerator N Q a
    let S := A*RetainedRectangleRootSelection.meshDenominator N Q
    Γ ⊢[PRAAx] bounded (RetainedKernelDividedDifference.numerator p y h L S u v)
      (h*(num 4*H*ceilingNumerator j y)) (unit j) := by
  intro L S
  have hS : Γ ⊢[PRAAx] le one S := by ipra_pos [hA, hN, hQ] using [S, RetainedRectangleRootSelection.meshDenominator]
  exact numerator_bound_at_ceiling _ _ _ _ _ _ _ _ _ hy hS
    (refined_left_abscissa_cap N Q A a ha) hsmall hH hp

/-- An integer secant certificate for all exponents at most three
halves on the original small smoothing interval. -/
theorem smoothing_amplitude_secant (y h : PTm n) (small : Γ ⊢[PRAAx] le (num 8*h) y) :
    Γ ⊢[PRAAx] le (pw (num 5) two*pw (y+h) (num 3))
      (pw (num 5*y+num 8*h) two*y) := by
  refine le_congr ?_ ?_ (by ipra_le! with [mul_le_mul_left (h*h) small, mul_le_mul_left (y*h) small] :
    Γ ⊢[PRAAx] le (num 25*((y+h)*(y+h)*(y+h))) ((num 5*y+num 8*h)*(num 5*y+num 8*h)*y))
  · ipra_pow_eq
  · ipra_pow_eq

/-- A secant of slope 8/5 bounds the actual unnormalized radial
amplitude at the two smoothing endpoints. The only extra term is
the earlier dyadic root-rounding allowance. -/
theorem left_radial_amplitude_secant (p y h L S : PTm n) (hy : Γ ⊢[PRAAx] le one y)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (small : Γ ⊢[PRAAx] le (num 8*h) y) :
    let a := monus (two*S) L
    Γ ⊢[PRAAx] le ((num 5*y)*RetainedCrossedRootAmplitude.amplitude p a S (y+h))
      ((num 5*y+num 8*h)*(RetainedCrossedRootAmplitude.amplitude p a S y+pw y (num 3))) := by
  intro a
  have half : Γ ⊢[PRAAx] le (two*L) S := by ipra_le! with [hx]
  have inside : Γ ⊢[PRAAx] le L (two*S) := by ipra_le! with [half]
  have above : Γ ⊢[PRAAx] le a (num 3*S) := le_trans (Common.monus_le_self _ _) (by ipra_le!)
  have read : Γ ⊢[PRAAx] monus (num 3*S) a ≐ S+L :=
    (congrMonus ((by ipra_ring : Γ ⊢[PRAAx] num 3*S ≐ S+two*S).eqTrans
      ((congrAdd (.eqRefl S) (eq_add_of_le inside)).eqTrans (add_assoc _ _ _).eqSymm)) (.eqRefl _)).eqTrans (add_monus _ _)
  have exponent : Γ ⊢[PRAAx] le (two*monus (num 3*S) a) (num 3*S) := by ipra_le! with [half, read]
  have homogeneous : Γ ⊢[PRAAx] le (pw (num 5*y) two*pw (y+h) (num 3))
      (pw (num 5*y+num 8*h) two*pw y (num 3)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_right (pw y two) (smoothing_amplitude_secant y h small))
  exact RetainedCrossedRootAmplitude.amplitude_le_of_scaled_power p a S y (y+h)
    (num 5*y) (num 5*y+num 8*h) two (num 3) hS Common.one_le_two hy (le_add_right _ _)
    above exponent homogeneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPowerAmplitude
