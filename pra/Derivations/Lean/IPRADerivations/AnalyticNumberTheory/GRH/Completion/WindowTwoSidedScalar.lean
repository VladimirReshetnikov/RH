import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterTest

/-!
# A nonnegative real value bounds itself from both sides

The upper bound of the window at the foot (`WindowTwoSidedAbstract.window_upper`) contains an
upper bound `Λ` of the anchor scalar of the last real stage, and the two-sided bound of the root
sum on the vertical path (`VerticalBoundAbstract.window_two_sided`) divides by a lower bound
`ll/ld` of the anchor scalar of the vertical path, which starts at the same value
(`lamFoot` of `FootJoinStart`). Only the ratio `Λ·ld/ll` enters the constant of the vertical path.
The two bounds of the anchor scalar that the tree proves are far apart
(`ScheduleGuardsUnit.schedule_scalar_unit`: `Λ0`, for every stage;
`AnchorScalarLower.schedule_scalar_lower`: `(l0n/l0d)·((2^q − 1)/(2^q·3^R))^t`), so the ratio taken
from them grows geometrically in the number of real stages.

The anchor scalar of the real path is a nonnegative real
(`AnchorScalarLower.schedule_scalar_positive`), so it has a rational value, and that value bounds
it from both sides. With `N = numerator (fstT c)`, `D = denominatorOf (fstT c)` (the nonnegative
numerator and the denominator of the code of the real part):

* `positive_norm_square`: `D²·normNumerator c = N²·rawDen(c)²` for `positive c`;
* `positive_self_bounded`: **`|c| ≤ N/D`**;
* `positive_self_lower`: **`|c| ≥ N/D`**.

Used with `c` the anchor scalar of the last real stage: `Λ = N/D` in `window_upper` and
`l0n/l0d = N/D` in `VerticalAnchorLower` give the ratio `Λ·l0d/l0n = 1`, whatever the number of
stages. (`VerticalAnchorLower` also asks `1 ≤ l0n`; for a value with a positive lower bound
`cl/cv`, `cl ≥ 1`, this is `RealClusterTest.axis_real_lower`.)

Not proved here: `positive c` is a hypothesis. The use described above is not assembled.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowTwoSidedScalar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf denominatorOf)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalLowerBounds (lower)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianPositiveRealArithmetic (positive numerator)
open RealClusterSign (axis_imaginary)
open RealClusterCone (norm_numerator_value)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The squared norm of a nonnegative real value at the raw denominator:
`D²·normNumerator c = N²·(D·D′)²`, `D′` the denominator of the imaginary part. -/
theorem positive_norm_square (c : PTm n) (hc : Γ ⊢[PRAAx] positive c) :
    Γ ⊢[PRAAx] (denominatorOf (fstT c)*denominatorOf (fstT c))*normNumerator c ≐
      (numerator (fstT c)*numerator (fstT c))*
        ((denominatorOf (fstT c)*denominatorOf (sndT c))*
          (denominatorOf (fstT c)*denominatorOf (sndT c))) := by
  have nv := norm_numerator_value c hc.andE₂
  have z := natEq (axis_imaginary c hc.andE₁)
  simp only [Q.mk_zero, map_zero] at z; rw [z] at nv
  apply deriveNat; simp only [Q.mk_mul, map_mul]
  linear_combination 𝔞 (denominatorOf (fstT c)) * 𝔞 (denominatorOf (fstT c)) * nv

/-- **A nonnegative real value is at most its rational value.** -/
theorem positive_self_bounded (c : PTm n) (hc : Γ ⊢[PRAAx] positive c) :
    Γ ⊢[PRAAx] bounded c (numerator (fstT c)) (denominatorOf (fstT c)) :=
  GaussianRationalMetric.bounded_of_cleared c (rawGaussian c) (rawDen c) _ _ (raw_den_positive c)
    (RationalArgmin.denominator_positive (fstT c)) (raw_represents c)
    (le_congr (.eqRefl _) (positive_norm_square c hc) (le_refl _))

/-- **A nonnegative real value is at least its rational value.** -/
theorem positive_self_lower (c : PTm n) (hc : Γ ⊢[PRAAx] positive c) :
    Γ ⊢[PRAAx] lower c (numerator (fstT c)) (denominatorOf (fstT c)) :=
  GaussianRationalLowerBounds.lower_from_representation c (rawGaussian c) (rawDen c) _ _
    (raw_den_positive c) (RationalArgmin.denominator_positive (fstT c)) (raw_represents c)
    (le_congr (positive_norm_square c hc) (.eqRefl _) (le_refl _))

#print axioms positive_norm_square
#print axioms positive_self_bounded
#print axioms positive_self_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowTwoSidedScalar
