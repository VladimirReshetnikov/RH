import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourPowerMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelDividedDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootAmplitude

/-! # Sharp real amplitude of the original left-contour power sample -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPowerAmplitude

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product_one_left bounded_product bound_congr)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianReciprocalHorner (qmul_associative)
open RetainedHorizontalContourKernel (powerSample)
open ComplexQuarticVariation (weight weight_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem relative_root_bound (p N L S : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S)) :
    Γ ⊢[PRAAx] le (rootWeight p (monus (two*S) L) S N) (rootWeight p (num 13) (num 8) N) := by
  let a := monus (two*S) L
  let R := num 8*S
  have eight : Γ ⊢[PRAAx] le one (num 8 : PTm n) := Common.one_le_succ (num 7)
  have hR := positive_product _ _ eight hS
  have inside : Γ ⊢[PRAAx] le L (two*S) := Common.mul_cancel_le eight (by ipra_le sl hx + 13 * 𝔞 S)
  have ea : Γ ⊢[PRAAx] le (num 13*S) (num 8*a) := by ipra_le sl hx with 8 * natEq (eq_add_of_le inside)
  exact le_congr (rw_equivalent_exponents p N hS hR (by ipra_ring)).eqSymm
    (rw_equivalent_exponents p N hR eight (by ipra_ring)) (rw_exponent_anti p R N hR hN ea)

/-- An eighth-power test on the rational amplitude scale pays the exact
real weight already stored in the original power sample. -/
theorem scaled_weight_bound (p N L S C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (hscale : Γ ⊢[PRAAx] le (pw N (num 3)*pw D (num 8)) (pw C (num 8))) :
    Γ ⊢[PRAAx] le (D*pw N two*rootWeight p (monus (two*S) L) S N) (C*unit p) := by
  let v := rootWeight p (num 13) (num 8) N
  let U := unit p
  let k : PTm n := num 8
  have hv : Γ ⊢[PRAAx] le (pw v k*pw N (num 13)) (pw U k) :=
    le_congr (.eqRefl _) (pw_pow two p k).eqSymm (rw_spec_le p (num 13) k N (Common.one_le_succ (num 7)))
  have readN : Γ ⊢[PRAAx] pw (pw N two) k ≐ pw N (num 3)*pw N (num 13) :=
    (pw_pow _ _ _).eqTrans ((congrAp2 powF (by unfold k; ipra_ring : Γ ⊢[PRAAx] two*k ≐ num 3+num 13) (.eqRefl _)).eqTrans (pw_add N (num 3) (num 13)))
  have expand : Γ ⊢[PRAAx] pw (D*pw N two*v) k ≐ (pw N (num 3)*pw D k)*(pw v k*pw N (num 13)) :=
    (pw_mul_bases _ _ _).eqTrans ((congrMul (pw_mul_bases _ _ _) (.eqRefl _)).eqTrans
      ((congrMul (congrMul (.eqRefl _) readN) (.eqRefl _)).eqTrans (by ipra_ring)))
  exact le_trans (mul_le_mul_left (D*pw N two) (relative_root_bound p N L S hN hS hx))
    (PowerCleared.pw_le_cancel (k := num 7) (le_congr expand.eqSymm (pw_mul_bases C U k).eqSymm (Common.mul_le_mul hscale hv)))

/-- The original power sample has amplitude bounded by N times the
three-eighths scale, with the existing phase rounding allowance. -/
theorem power_sample_bound (p N L S a b C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (hscale : Γ ⊢[PRAAx] le (pw N (num 3)*pw D (num 8)) (pw C (num 8))) :
    Γ ⊢[PRAAx] bounded (powerSample p N L S a b) (N*C*(unit p+two)) (D*unit p) := by
  let k := monus (two*S) L
  let w := rootWeight p k S N
  let U := unit p
  let A := pw N (num 3)
  let X := naturalPoint A
  let Q := weight p k S N
  let P := ComplexPhase.sample p N b a S
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have raw : Γ ⊢[PRAAx] bounded (qmul X Q) (A*w) U :=
    bounded_product_one_left hU (natural_point_bound A) (weight_bound p k S N)
  have sharp : Γ ⊢[PRAAx] bounded (qmul X Q) (N*C) D :=
    bounded_radius_mono _ _ _ _ _ hU hD (by
      dsimp only [A, U]
      ipra_le 𝔞 N * sl (scaled_weight_bound p N L S C D hN hS hx hscale) with
        𝔞 D * 𝔞 w * natEq (show Γ ⊢[PRAAx] pw N (num 3) ≐ pw N two*N from pw_succ N two)) raw
  have phase : Γ ⊢[PRAAx] bounded P (U+two) U := ComplexPhaseMagnitude.sample_bound p N b a S (.andI hN hS)
  have read : Γ ⊢[PRAAx] powerSample p N L S a b ≐ qmul (qmul X Q) P :=
    (natScale_as_product A (qmul Q P)).eqTrans (qmul_associative X Q P).eqSymm
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (bounded_product _ _ _ _ _ _ hD hU sharp phase)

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
  have readN : Γ ⊢[PRAAx] pw N b ≐ pw N (num 3)*pw N (num 5) :=
    (congrAp2 powF (by unfold b; ipra_ring : Γ ⊢[PRAAx] b ≐ num 3+num 5) (.eqRefl _)).eqTrans (pw_add N (num 3) (num 5))
  have expand (x : PTm n) : Γ ⊢[PRAAx] pw (N*x) b ≐ pw N (num 3)*(pw x b*pw N (num 5)) :=
    (pw_mul_bases _ _ _).eqTrans ((congrMul readN (.eqRefl _)).eqTrans (by ipra_ring))
  have lower : Γ ⊢[PRAAx] le (pw w b*pw N (num 5)) (pw P b) :=
    le_congr (.eqRefl _) (pw_pow two j b).eqSymm (rw_spec_le j (num 5) b N (Common.one_le_succ (num 7)))
  have upper : Γ ⊢[PRAAx] le (pw P b) (pw (succ w) b*pw N (num 5)) := by
    refine .orE (lt_or_le w P) ?_ ?_
    · exact le_of_lt (lt_congr (pw_pow two j b).eqSymm (.eqRefl _) (rw_spec_gt j (num 5) b N Prf.hyp0))
    · exact le_trans (pw_le_pw b (le_trans Prf.hyp0 (le_succ_self w)))
        (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (pw (succ w) b) (BlockChain.one_le_pw' hN.wk (num 5))))
  exact .andI (le_congr (expand w).eqSymm (.eqRefl _) (mul_le_mul_left (pw N (num 3)) lower))
    (le_congr (.eqRefl _) (expand (succ w)).eqSymm (mul_le_mul_left (pw N (num 3)) upper))

theorem power_sample_against_ceiling (p j N L S a b : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S)) :
    Γ ⊢[PRAAx] bounded (powerSample p N L S a b)
      (N*ceilingNumerator j N*(unit p+two)) (unit j*unit p) :=
  power_sample_bound _ _ _ _ _ _ _ _ hN hS (unit_positive _) hx (ceiling_eighth_enclosure j N hN).andE₂

private theorem smoothing_scale (y h C D : PTm n) (hsmall : Γ ⊢[PRAAx] le (num 8*h) y)
    (hscale : Γ ⊢[PRAAx] le (pw y (num 3)*pw D (num 8)) (pw C (num 8))) :
    Γ ⊢[PRAAx] le (pw (y+h) (num 3)*pw (num 8*D) (num 8)) (pw (num 9*C) (num 8)) := by
  let A : PTm n := num 8; let B : PTm n := num 9; let t : PTm n := num 3; let r : PTm n := num 5; let k : PTm n := num 8
  have ksplit : Γ ⊢[PRAAx] k ≐ t+r := by unfold k t r; ipra_ring
  have split (x : PTm n) : Γ ⊢[PRAAx] pw x k ≐ pw x t*pw x r := (congrAp2 powF ksplit (.eqRefl _)).eqTrans (pw_add _ _ _)
  have cubic : Γ ⊢[PRAAx] le (pw A t*pw (y+h) t) (pw B t*pw y t) :=
    le_congr (pw_mul_bases _ _ _) (pw_mul_bases _ _ _) (pw_le_pw t (by dsimp only [A, B]; ipra_le sl hsmall))
  have factor : Γ ⊢[PRAAx] le (pw A r) (pw B r) := pw_le_pw _ (by unfold A B; ipra_le 1)
  have first : Γ ⊢[PRAAx] le (pw (y+h) t*(pw A k*pw D k)) (pw B k*(pw y t*pw D k)) :=
    le_congr ((by ipra_ring : Γ ⊢[PRAAx] pw A t*pw (y+h) t*(pw A r*pw D k) ≐ pw (y+h) t*((pw A t*pw A r)*pw D k)).eqTrans
        (congrMul (.eqRefl _) (congrMul (split A).eqSymm (.eqRefl _))))
      ((by ipra_ring : Γ ⊢[PRAAx] pw B t*pw y t*(pw B r*pw D k) ≐ (pw B t*pw B r)*(pw y t*pw D k)).eqTrans
        (congrMul (split B).eqSymm (.eqRefl _)))
      (Common.mul_le_mul cubic (mul_le_mul_right (pw D k) factor))
  exact le_congr (congrMul (.eqRefl _) (pw_mul_bases A D k).eqSymm) (pw_mul_bases B C k).eqSymm
    (le_trans first (mul_le_mul_left (pw B k) hscale))

private theorem endpoint_budget (y h H C P : PTm n)
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le y (h*H))
    (hP : Γ ⊢[PRAAx] le (num 8) P) :
    Γ ⊢[PRAAx] le ((y+h+y)*(num 9*C)*(P+two)) ((h*(num 4*H*C))*(num 8*P)) := by
  ipra_le 32*𝔞 C*𝔞 P*sl hH + (2*𝔞 C*𝔞 P + 3*𝔞 C)*sl hsmall + 5*𝔞 C*𝔞 y*sl hP +
    7*𝔞 C*𝔞 y*𝔞 P + 7*𝔞 C*𝔞 h*𝔞 P + 𝔞 C*𝔞 y + 6*𝔞 C*𝔞 h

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
  let Y := y+h; let P := unit p; let B := num 8*D; let A := num 9*C
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 7)) hD
  have upperScale := smoothing_scale y h C D hsmall hscale
  have lowerScale : Γ ⊢[PRAAx] le (pw y (num 3)*pw B (num 8)) (pw A (num 8)) :=
    le_trans (mul_le_mul_right (pw B (num 8)) (pw_le_pw (num 3) (le_add_right y h))) upperScale
  have den := positive_product _ _ hB (unit_positive p)
  have P8 : Γ ⊢[PRAAx] le (num 8) P :=
    le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hp)
  exact bounded_radius_mono _ _ _ _ _ den hD
    (by dsimp only [Y, A, B]; ipra_le 𝔞 D * sl (endpoint_budget y h H C P hsmall hH P8))
    (GaussianMonicResidualRadius.bounded_difference_same_den _ _ _ _ _ den
      (power_sample_bound p Y L S a b A B (le_trans hy (le_add_right _ _)) hS hB hx upperScale)
      (power_sample_bound p y L S a b A B hy hS hB hx lowerScale))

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
  dsimp only [RetainedRectangleRootSelection.leftNumerator, RetainedRectangleRootSelection.meshDenominator]
  ipra_le 8 * 𝔞 A * 𝔞 Q * sl ha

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
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ hA
      (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hQ)
  exact numerator_bound_at_ceiling _ _ _ _ _ _ _ _ _ hy hS
    (refined_left_abscissa_cap N Q A a ha) hsmall hH hp

/-- An integer secant certificate for all exponents at most three
halves on the original small smoothing interval. -/
theorem smoothing_amplitude_secant (y h : PTm n) (small : Γ ⊢[PRAAx] le (num 8*h) y) :
    Γ ⊢[PRAAx] le (pw (num 5) two*pw (y+h) (num 3))
      (pw (num 5*y+num 8*h) two*y) := by
  have e1 := natEq (show Γ ⊢[PRAAx] pw (num 5) two ≐ num 25 from pw_numeral 5 2)
  have e2 := natEq (show Γ ⊢[PRAAx] pw (y+h) (num 3) ≐ ((y+h)*(y+h))*(y+h) from
    (pw_succ (y+h) two).eqTrans (congrMul (Common.pw_two (y+h)) (.eqRefl _)))
  have e3 := natEq (Common.pw_two (Γ := Γ) (num 5*y+num 8*h))
  ipra_le (4*𝔞 h*𝔞 h + 2*𝔞 y*𝔞 h) * sl small + 3*𝔞 y*𝔞 y*𝔞 h + 𝔞 y*𝔞 h*𝔞 h + 7*𝔞 h*𝔞 h*𝔞 h with
    𝔞 y * e3 - 𝔞 (pw (y+h) (num 3)) * e1 - 25 * e2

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
  have half : Γ ⊢[PRAAx] le (two*L) S := Common.mul_cancel_le (Common.one_le_succ (num 3)) (by ipra_le sl hx + 𝔞 S)
  have inside : Γ ⊢[PRAAx] le L (two*S) := by ipra_le sl half + 𝔞 L + 𝔞 S
  have above : Γ ⊢[PRAAx] le a (num 3*S) := le_trans (Common.monus_le_self _ _) (by ipra_le 𝔞 S)
  have read : Γ ⊢[PRAAx] monus (num 3*S) a ≐ S+L :=
    (congrMonus ((by ipra_ring : Γ ⊢[PRAAx] num 3*S ≐ S+two*S).eqTrans
      ((congrAdd (.eqRefl S) (eq_add_of_le inside)).eqTrans (add_assoc _ _ _).eqSymm)) (.eqRefl _)).eqTrans (add_monus _ _)
  have exponent : Γ ⊢[PRAAx] le (two*monus (num 3*S) a) (num 3*S) := by ipra_le sl half with 2 * natEq read
  have homogeneous : Γ ⊢[PRAAx] le (pw (num 5*y) two*pw (y+h) (num 3))
      (pw (num 5*y+num 8*h) two*pw y (num 3)) :=
    le_congr ((by ipra_ring : Γ ⊢[PRAAx] (pw (num 5) two*pw (y+h) (num 3))*pw y two ≐
        (pw (num 5) two*pw y two)*pw (y+h) (num 3)).eqTrans (congrMul (pw_mul_bases _ _ _).eqSymm (.eqRefl _)))
      ((by ipra_ring : Γ ⊢[PRAAx] (pw (num 5*y+num 8*h) two*y)*pw y two ≐
        pw (num 5*y+num 8*h) two*(pw y two*y)).eqTrans (congrMul (.eqRefl _) (pw_succ y two).eqSymm))
      (mul_le_mul_right (pw y two) (smoothing_amplitude_secant y h small))
  exact RetainedCrossedRootAmplitude.amplitude_le_of_scaled_power p a S y (y+h)
    (num 5*y) (num 5*y+num 8*h) two (num 3) hS Common.one_le_two hy (le_add_right _ _)
    above exponent homogeneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPowerAmplitude
