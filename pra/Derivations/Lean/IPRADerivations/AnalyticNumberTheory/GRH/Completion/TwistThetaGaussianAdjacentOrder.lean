import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalGaussian
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialOrder
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedPositiveExponentialOrder
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! Adjacent Gaussian arguments are ordered even though their actual
nested observations of π may use different rational clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianAdjacentOrder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianNamedPositiveExponentialOrder (scalar_coordinate_distance)
open GaussianPositiveExponentialOrder (argument_and_cutoff_monotone radius_real_representation)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_at_earlier_precisions distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product)
open RationalArgmin (rationalLE)
open RationalValueBounds (upper_of_radius)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_sample_at pi_guard)
open TwistThetaOriginalGaussian (piClock argumentPiClock argumentRadius weightCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem pi_cross_budget (p k l : PTm n)
    (hk : Γ ⊢[PRAAx] le p k) (hl : Γ ⊢[PRAAx] le p l) :
    let J := unit p
    let A := piNumerator k
    let B := piDenominator k
    let C := piNumerator l
    let D := piDenominator l
    Γ ⊢[PRAAx] le (J*(A*D)) (J*(C*B)+two*(B*D)) := by
  intro J A B C D
  have hJ := unit_positive (Γ := Γ) p
  have hB := (pi_guard (Γ := Γ) k).andE₁
  have hD := (pi_guard (Γ := Γ) l).andE₁
  have raw := distance_at_earlier_precisions p p k l hk hl (GaussianGammaHalfPiName.grid_coherence k l)
  have read : Γ ⊢[PRAAx] distanceBounded (radiusPoint A B) (radiusPoint C D) (J+J) (J*J) :=
    distance_congr ((GaussianGammaHalfPiName.sample_at k zero).eqSymm.eqTrans (pi_sample_at k zero))
      ((GaussianGammaHalfPiName.sample_at l zero).eqSymm.eqTrans (pi_sample_at l zero))
      (.eqRefl _) (.eqRefl _) raw
  have near := distance_radius_mono _ _ _ _ two J (positive_product J J hJ hJ) hJ
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl ((J+J)*J))) read
  have ordered := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ two J hJ near)
  let L := RationalRepresentedUpper.left (ZT.ofNat A) D J
  let R := RationalRepresentedUpper.right (ZT.ofNat C) B D two J
  have signed := RationalRepresentedUpper.to_signed _ _ _ _ B D two J
    (radius_real_representation A B hB) (radius_real_representation C D hD) ordered
  have exactSlack : ZT.toZ Γ L + 𝔞(PolynomialBisection.slack L R) = ZT.toZ Γ R := zle_toZ signed
  refine le_of_eq_add (d := PolynomialBisection.slack L R) (deriveNat ?_)
  simp only [L, R, RationalRepresentedUpper.left, RationalRepresentedUpper.right,
    ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, Q.mk_add, map_mul, map_add] at exactSlack ⊢
  linear_combination -exactSlack

/-- The step from n to n+1 pays any discrepancy between the actual π
samples once n is below the observer's dyadic denominator. -/
theorem adjacent_pi_argument_cleared (n₀ U p k l : PTm n)
    (paid : Γ ⊢[PRAAx] le n₀ (unit p)) (hk : Γ ⊢[PRAAx] le p k) (hl : Γ ⊢[PRAAx] le p l) :
    Γ ⊢[PRAAx] le (piNumerator k*(n₀*U*(n₀*U))*piDenominator l)
      (piNumerator l*(succ n₀*U*(succ n₀*U))*piDenominator k) := by
  let J := unit p
  let A := piNumerator k*piDenominator l
  let C := piNumerator l*piDenominator k
  let D := piDenominator k*piDenominator l
  have hJ := unit_positive (Γ := Γ) p
  have grow : Γ ⊢[PRAAx] le (two*D) C :=
    le_congr (by dsimp only [D] ; ipra_ring) (.eqRefl C)
      (mul_le_mul_right (piDenominator k) (pi_guard (Γ := Γ) l).andE₂)
  have small : Γ ⊢[PRAAx] le (n₀*(two*D)) (J*C) := Common.mul_le_mul paid grow
  have widened : Γ ⊢[PRAAx] le n₀ (two*n₀+one) := by ipra_le!
  have delta : Γ ⊢[PRAAx] le (n₀*n₀*(two*D)) ((two*n₀+one)*(J*C)) :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left n₀ small))
      (mul_le_mul_right (J*C) widened)
  have budget : Γ ⊢[PRAAx] le ((n₀*n₀)*(J*A)) ((n₀*n₀)*(J*C+two*D)) :=
    mul_le_mul_left (n₀*n₀) (pi_cross_budget p k l hk hl)
  have expand : Γ ⊢[PRAAx] le ((n₀*n₀)*(J*C+two*D)) (J*(C*(succ n₀*succ n₀))) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left ((n₀*n₀)*(J*C)) delta)
  have upper : Γ ⊢[PRAAx] le (J*(A*(n₀*n₀))) (J*(C*(succ n₀*succ n₀))) :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) budget) expand
  have cleared : Γ ⊢[PRAAx] le (A*(n₀*n₀)) (C*(succ n₀*succ n₀)) := Common.mul_cancel_le hJ upper
  exact le_congr (by dsimp only [A]; ipra_ring) (by dsimp only [C] ; ipra_ring)
    (mul_le_mul_right (U*U) cleared)

private theorem pi_clock_late (A x p : PTm n) : Γ ⊢[PRAAx] le p (piClock A x p) := by
  ipra_le! using [piClock, argumentPiClock, GaussianRadiusExponentialName.inputPrecision,
    GaussianBoundedConstantProductName.clock, GaussianPositiveRationalExponentialDecay.inverseQuery,
    GaussianFastValueCut.exponent]

set_option maxHeartbeats 600000 in
/-- The actual positive Taylor sums in two adjacent native Gaussian
weights are ordered at their own cutoffs. -/
theorem adjacent_original_denominator_order (n₀ U V p x : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (paid : Γ ⊢[PRAAx] le n₀ (unit p)) :
    let A := n₀*U
    let C := succ n₀*U
    let k := piClock A x p
    let l := piClock C x p
    let a := radiusPoint (piNumerator k*(A*A)) (piDenominator k*(V*V))
    let b := radiusPoint (piNumerator l*(C*C)) (piDenominator l*(V*V))
    Γ ⊢[PRAAx] rationalLE (fstT (scalarSum a (weightCutoff A x p))) (fstT (scalarSum b (weightCutoff C x p))) := by
  intro A C k l a b
  let F := piDenominator k*(V*V)
  let E := piDenominator l*(V*V)
  have hF : Γ ⊢[PRAAx] le one F := by ipra_pos with [hV, (pi_guard (Γ := Γ) k).andE₁] using [F]
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hV, (pi_guard (Γ := Γ) l).andE₁] using [E]
  have cleared := adjacent_pi_argument_cleared n₀ U p k l paid (pi_clock_late A x p) (pi_clock_late C x p)
  have real : Γ ⊢[PRAAx] rationalLE (fstT a) (fstT b) :=
    GaussianRationalMetric.comparison_of_cleared _ _ _ _ F E hF hE
      (radius_real_representation _ _ hF) (radius_real_representation _ _ hE)
      (le_congr (by dsimp only [E, A]; ipra_ring) (by dsimp only [F, C]; ipra_ring) (mul_le_mul_right (V*V) cleared))
  let r := argumentRadius A x
  let s := argumentRadius C x
  let q := GaussianPositiveRationalExponentialDecay.inverseQuery p+num 4
  have aa : Γ ⊢[PRAAx] le A C := mul_le_mul_right U (le_succ_self n₀)
  have order : Γ ⊢[PRAAx] le r s := add_le_add_right two (mul_le_mul_right (GaussianNameBounds.U
    GaussianGammaHalfPiName.nameF x) (sq_le_sq aa))
  have double := add_le_add₂ order order
  have cutoff : Γ ⊢[PRAAx] le (GaussianRationalExponentialTail.cutoff r q)
      (GaussianRationalExponentialTail.cutoff s q) :=
    add_le_add₂ double (add_le_add_right _ (Common.mul_le_mul order double))
  have next := le_congr (GaussianRationalExponentialTail.last_successor r q).eqSymm
    (GaussianRationalExponentialTail.last_successor s q).eqSymm cutoff
  exact argument_and_cutoff_monotone a b _ _ (actual_positive_fraction _ _ hF) (actual_positive_fraction _ _ hE)
    real ((succ_monus_succ _ _).eqSymm.eqTrans next)

#print axioms adjacent_pi_argument_cleared
#print axioms adjacent_original_denominator_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianAdjacentOrder
