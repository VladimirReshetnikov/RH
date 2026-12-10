import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalClassSum
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalFiberRightInverse

/-!
# The function of Newman's method for the tower of levels

For the level `q = M^e`, a chart `J`, a stage `k` of the nonprincipal tables and a stage `k'` of
the pole-corrected principal source of the base `M`, and a point `z` with displacement
`x = z - c` from the pole `c = centeredVertex J one zero one zero`,

    newmanFunction M e J k k' z = x·characterSum q J k z + (1 - x·G'(z)/G(z)).

It is the value at `z` of `(s-1)·Σ_χ (-L'/L)(s, χ)` over all characters of the level, written
without a division by `s-1`: the sum of the nonprincipal logarithmic derivatives times `s-1`,
plus one, minus `s-1` times the logarithmic derivative of `G(s) = (s-1)·L(s, χ₀)`.

* `newman_function_bounded`: on the disk of radius `1/N` about `1`, for `N` above the thresholds
  of the guards, `|newmanFunction| ≤ count q + 2`.
* `displacement_times_model`: if `x` is invertible, `newmanFunction` equals
  `x·(characterSum q J k z + principalModel M J k' z)`.
* `scaled_sum_against_newman_function`: if `characterSum + principalModel` is within `A/D` of a
  number `S` (for the class sum: `PrimeWindowTowerPrincipalClassSum.
  class_sum_through_log_derivatives`), and `|x| ≤ 1`, then `newmanFunction` is within `A/D` of
  `x·S`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerNewmanFunction

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiberRightInverse (multiply_negative_right)
open GaussianRationalHorner (evaluate positive_product qadd qmul)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product qone qone_bounded
  reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator)
open PrincipalRightUniformDerivative (derivativeCap)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedAxisGridDistance (withinAxis distance_to_axis)
open PrimeWindowTowerCharactersSum (characterSum character_sum_bounded)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerGuardStage (uniformStage)
open PrimeWindowTowerPrincipalColumn (principalModel)
open PrimeWindowTowerPrincipalGuard (principal_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The function of Newman's method: `x·Σ_o (-V_o'/V_o)(z) + (1 - x·G'(z)/G(z))`, where
`x = z - c` is the displacement from the pole. -/
def newmanFunction (M e J k k' z : PTm n) : PTm n :=
  qadd (qmul (qsub z (centeredVertex J one zero one zero)) (characterSum (pw M e) J k z))
    (qsub qone (qmul (qsub z (centeredVertex J one zero one zero))
      (quotient (GaussianRationalHornerDerivative.evaluate (source M J k') z)
        (evaluate (source M J k') z))))

/-- **The bound on the disk.** At every mesh vertex in the disk of radius `1/N` about `1`, for
`N` above the thresholds of the guards, the function of Newman's method has absolute value at
most `count (M^e) + 2`. -/
theorem newman_function_bounded (M A e J k u S H i r N : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hi₁ : Γ ⊢[PRAAx] le S (two*i)) (hi₂ : Γ ⊢[PRAAx] le i (num 4*S))
    (hr : Γ ⊢[PRAAx] lt r (two*(S*H)))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hNc : Γ ⊢[PRAAx] le (collarScale M J) N)
    (hNd : Γ ⊢[PRAAx] le (derivativeCap M J*poleDenominator M) N)
    (near : Γ ⊢[PRAAx] withinAxis S H i r N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J S) k) :
    Γ ⊢[PRAAx] bounded
      (newmanFunction M e J k (reportStage M J u) (centeredVertex J S H i r))
      (count (pw M e)+(one+one)) one := by
  let q := pw M e
  let z := centeredVertex J S H i r
  let x := qsub z (centeredVertex J one zero one zero)
  let CS := characterSum q J k z
  let C := source M J (reportStage M J u)
  let Lq := quotient (GaussianRationalHornerDerivative.evaluate C z) (evaluate C z)
  have hM1 : Γ ⊢[PRAAx] le one M := le_trans Common.one_le_two hM
  have hNpos : Γ ⊢[PRAAx] le one N :=
    le_trans (positive_product _ _
      (positive_product _ _ (Common.one_le_succ (num 7)) hM1) (Common.one_le_succ _)) hNc
  have hx : Γ ⊢[PRAAx] bounded x one N := distance_to_axis J S H i r N hS hNpos near
  have hN1 : Γ ⊢[PRAAx] le one (N*one) := positive_product _ _ hNpos (le_refl one)
  exact bounded_sum_one
    (bounded_radius_mono _ _ _ _ _ hN1 (le_refl one) (by ipra_le 0)
      (bounded_product x CS one N (count q*N) one hNpos (le_refl one) hx
        (character_sum_bounded M A e J k S H i r N hM h4 he hS hH
          (by ipra_le sl hi₁ + 30 * 𝔞 i) hi₂ hr level hN near hk)))
    (bounded_sum_one qone_bounded (bounded_negative _ _ _ (le_refl one)
      (bounded_radius_mono _ _ _ _ _ hN1 (le_refl one) (by ipra_le sl hNd)
        (bounded_product x Lq one N (derivativeCap M J*poleDenominator M) one hNpos (le_refl one) hx
          (principal_guard M J u S H i r N hM1 hS (le_trans hH (le_add_left (num 8) J)) hi₁
            hi₂ (le_of_lt hr) hNc near).andE₂))))

/-- **The function of Newman's method as the displacement times the model.** For an invertible
displacement `x`, `newmanFunction = x·(characterSum + principalModel)`. -/
theorem displacement_times_model (M e J k k' z g : PTm n) (hg : Γ ⊢[PRAAx] le one g)
    (hx : Γ ⊢[PRAAx] lower (qsub z (centeredVertex J one zero one zero)) one g) :
    Γ ⊢[PRAAx] qmul (qsub z (centeredVertex J one zero one zero))
        (qadd (characterSum (pw M e) J k z) (principalModel M J k' z)) ≐
      newmanFunction M e J k k' z :=
  let x := qsub z (centeredVertex J one zero one zero)
  (qmul_add x _ _).eqTrans (qadd_congr (.eqRefl _)
    ((qmul_add x _ _).eqTrans (qadd_congr
      (reciprocal_identity_of_lower x one g (le_refl _) hg hx)
      (multiply_negative_right x _))))

/-- **The scaled sum against the function of Newman's method.** If `characterSum +
principalModel` is within `A/D` of `S` and the displacement `x` satisfies `1/g ≤ |x| ≤ 1`, then
`newmanFunction` is within `A/D` of `x·S`. -/
theorem scaled_sum_against_newman_function (M e J k k' z g S A D : PTm n)
    (hg : Γ ⊢[PRAAx] le one g) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] lower (qsub z (centeredVertex J one zero one zero)) one g)
    (hx1 : Γ ⊢[PRAAx] bounded (qsub z (centeredVertex J one zero one zero)) one one)
    (h : Γ ⊢[PRAAx] distanceBounded
      (qadd (characterSum (pw M e) J k z) (principalModel M J k' z)) S A D) :
    Γ ⊢[PRAAx] distanceBounded (newmanFunction M e J k k' z)
      (qmul (qsub z (centeredVertex J one zero one zero)) S) A D :=
  distance_congr (displacement_times_model M e J k k' z g hg hx) (.eqRefl _) (one_mul A)
    (.eqRefl _) (distance_mul_left_one hD hx1 h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerNewmanFunction
