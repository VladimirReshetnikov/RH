import IPRADerivations.Core.EvalTactics
import IPRADerivations.Algebra.PowerDifference
import IPRADerivations.Analysis.Trigonometry.Cyclic.Chords.GaussianCyclicRootChord
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianCyclicAngleAxis
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalFejerKernel
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialImaginaryAxis

/-! On a fine observation clock the actual cyclic exponential sample
has enough modulus control to use the finite Fejér kernel. The far
bound uses a physical angular separation independent of the grid size. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianCyclicFejerConcentration

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd gd_le power_diff)
open GaussianArctangentExponentialPeriod (fullTurnRadius)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianCyclicAngleAxis (imaginary_samples)
open GaussianCyclicExponentialRoots (angleF angleData angle_input sample)
open GaussianCyclicRootChord (denominator denominator_positive reserve root_minus_one_proportional_margin)
open GaussianExponentialImaginaryAxis (imaginary_axis_modulus)
open GaussianExponentialReference (finite_reference index_below_rectangle)
open GaussianScalarExponentialProductTail (rectangleCutoff)
open GaussianImaginaryNameConjugation (imaginary_at negative_point)
open GaussianEuclideanDistanceName (fraction)
open GaussianRadiusExponentialName (inputPrecision query_bound)
open GaussianRationalDistanceOrder (distance_symmetric norm_from_distance_same)
open GaussianRationalFejerKernel (kernel kernel_far_bound)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded comparison_of_cleared qsub squaredTolerance squared_tolerance_represents)
open MetricTactics (bounded_difference_same)
open GaussianRationalReciprocal (bound_congr bounded_power power qone qone_bounded)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem cyclic_modulus (p r m x : PTm n) (h : Γ ⊢[PRAAx] GaussianCyclicExponentialRoots.source r m) :
    Γ ⊢[PRAAx] bounded (sample p r m x) (unit p+two) (unit p) := by
  let R : PTm n := fullTurnRadius
  let y := angleData r m x
  let j := inputPrecision R p
  let K := rectangleCutoff R p
  let a := ap2 angleF j y
  have hR : Γ ⊢[PRAAx] le one R := by
    unfold R fullTurnRadius GaussianArctangentExponentialPeriod.twiceRadius GaussianArctangentQuarterExponential.radius
    ipra_le 7
  have hr := angle_input r m x h
  have phase : Γ ⊢[PRAAx] GaussianExponentialImaginaryAxis.imaginary a :=
    (negative_point a (imaginary_at angleF j y (imaginary_samples r m x h.andE₁))).eqSymm
  have bound : Γ ⊢[PRAAx] bounded a R one := query_bound angleF R y p hr
  have range := index_below_rectangle (Γ := Γ) R R p p (le_add_right R R) (le_refl p)
  have near := finite_reference angleF R y p j K hr (le_refl j) range
  have cap := imaginary_axis_modulus a R p hR bound phase
  exact bound_congr (.eqRefl _) (by unfold unit; ipra_ring) (.eqRefl _)
    (norm_from_distance_same (unit_positive p) (distance_symmetric _ _ _ _ (unit_positive p) near) cap)

/-- One linear precision budget controls every power used by the
finite geometric sum. -/
private theorem power_margin (U M : PTm n) (pay : Γ ⊢[PRAAx] le (num 4*succ M) U) :
    Γ ⊢[PRAAx] le (pw (U+two) (succ M)) (two*pw U (succ M)) := by
  let W := U+two
  let F := pw W (succ M)
  let G := pw U (succ M)
  let J := gd W U (succ M)
  have difference : Γ ⊢[PRAAx] F ≐ G+two*J := by
    change Γ ⊢[PRAAx] pw (U+two) (succ M) ≐ pw U (succ M)+two*gd (U+two) U (succ M)
    ipra_lc natEq (power_diff (Γ := Γ) (U+two) U (succ M))
  have rate := gd_le (Γ := Γ) M (le_refl W) (le_add_right U two)
  have grow := mul_le_mul_left (num 4) rate
  have guard := mul_le_mul_right (pw W M) (le_trans pay (le_add_right U two))
  have cut : Γ ⊢[PRAAx] le (num 4*J) F :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) grow)
      (le_congr (.eqRefl _) ((mul_comm W (pw W M)).eqTrans (pw_succ W M).eqSymm) guard)
  change Γ ⊢[PRAAx] le F (two*G)
  ipra_le sl cut with -2*natEq difference

private theorem cyclic_wrap (p r m x M : PTm n) (h : Γ ⊢[PRAAx] GaussianCyclicExponentialRoots.source r m)
    (pay : Γ ⊢[PRAAx] le (num 4*succ M) (unit p)) :
    Γ ⊢[PRAAx] bounded (qsub (power (sample p r m x) (succ M)) qone) (num 3) one := by
  let U := unit p
  let S := sample p r m x
  have hU := unit_positive (Γ := Γ) p
  have outer := bounded_power S (U+two) U (succ M) hU (cyclic_modulus p r m x h)
  have margin : Γ ⊢[PRAAx] le (pw (U+two) (succ M)*one) (two*pw U (succ M)) :=
    le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (power_margin U M pay)
  have upper := bounded_radius_mono _ _ _ _ _ (GaussianFactorBudget.power_positive U (succ M) hU) (le_refl one) margin outer
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (bounded_difference_same (le_refl one) upper qone_bounded)

/-- At a first-half cyclic grid point a fixed positive angular margin
makes the Fejér weight at most `9*B²/(M+1)`. The chord budget below
makes the margin independent of the grid denominator. -/
theorem cyclic_kernel_far (p r m x M B : PTm n)
    (h : Γ ⊢[PRAAx] GaussianArctangentDivisionAngles.source r m) (hr : Γ ⊢[PRAAx] le one r)
    (hB : Γ ⊢[PRAAx] le one B) (hp : Γ ⊢[PRAAx] le (reserve m) (unit p))
    (powerPay : Γ ⊢[PRAAx] le (num 4*succ M) (unit p))
    (far : Γ ⊢[PRAAx] le (denominator m) ((two*r)*B)) :
    Γ ⊢[PRAAx] rationalLE (kernel (sample p r m x) (succ M)) (fraction (num 9*(B*B)) (succ M)) := by
  let Z := sample p r m x
  let D := denominator m
  let A := two*r
  let n := succ M
  have hD := denominator_positive (Γ := Γ) m h.andE₁
  have basic := root_minus_one_proportional_margin p r m x h hr hp
  have squared : Γ ⊢[PRAAx] rationalLE (squaredTolerance one B) (squaredTolerance A D) :=
    comparison_of_cleared _ _ _ _ _ _ (positive_product _ _ hB hB) (positive_product _ _ hD hD)
      (squared_tolerance_represents one B hB) (squared_tolerance_represents A D hD)
      (le_congr (by ipra_ring) (by unfold A; ipra_ring) (Common.mul_le_mul far far))
  have full : Γ ⊢[PRAAx] GaussianCyclicExponentialRoots.source r m :=
    .andI h.andE₁ (le_trans (le_congr (Common.mul_one_right r) (mul_comm r two)
      (mul_le_mul_left r Common.one_le_two)) h.andE₂)
  have raw := kernel_far_bound Z n (num 3) one B (Common.one_le_succ M) (le_refl one) hB
    (RationalArgmin.transitive squared basic) (cyclic_wrap p r m x M full powerPay)
  have eq : Γ ⊢[PRAAx] fraction ((num 3*B)*(num 3*B)) (n*(one*one)) ≐ fraction (num 9*(B*B)) n := by
    ipra_congr (fraction (var 0) (var 1) : PTm 2) with [by ipra_ring, by ipra_ring]
  exact RationalArgmin.rationalLE_congr (.eqRefl _) eq raw

#print axioms cyclic_kernel_far

end LeanProofs.IPRA.Analysis.GaussianCyclicFejerConcentration
