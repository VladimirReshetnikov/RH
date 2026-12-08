import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalRealLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisGridDistance

/-!
# The near-one guard for the pole-corrected principal source

`source M J k` is the scheduled Taylor table of the pole-corrected principal function
`G(s) = (s-1)·L(s, χ₀)` of the level `M` in the chart `J`, at the stage `k`. The stages
`reportStage M J u` are cofinal (`PrimeRemainderPrincipalLogDerivative.report_stage_late`).

`principal_guard`: at every mesh vertex `z = centeredVertex J S H i r`, the centered coordinate of
`i/S + i·(r/S - H)`, in the disk of radius `1/N` about `1`, with
`collarScale M J = 8·M·(1 + valueCap M J) ≤ N`, the value `G(z)` at a stage `reportStage M J u`
satisfies `|G(z)| ≥ 1/(8·M)`, and the Horner derivative satisfies
`|G'(z)/G(z)| ≤ 8·M·derivativeCap M J`.

This is `PrimeRemainderPrincipalRealLogDerivative.report_floor` at complex vertices of the disk
instead of real points of the collar, together with the bound for the logarithmic derivative. The
threshold depends on the level `M` and on the chart `J` only; the level is not a power here, so
for the tower of levels `M^e` the guard is applied at the base `M`
(`PrimeWindowTowerPrincipalLevel.euler_prefix_level`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalGuard

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalPoleCollar (stored_pole_lower)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_den
  distance_symmetric)
open GaussianRationalHorner (canonical_pair evaluate positive_product qmul)
open GaussianRationalLowerBounds (lower lower_congr inverse_bound)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product reciprocal)
open GaussianRationalTranslation (evaluate_congr)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderPrincipalLogDerivative (centerValue reportLength reportStage
  report_length_large)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (derivativeCap scheduled_derivative_bounded
  scheduled_distance valueCap)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open RationalNormalForm (normalize_well_formed)
open RetainedAxisGridDistance (withinAxis distance_to_axis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The near-one guard for the principal source.** In the disk of radius `1/N` about `1`, with
`collarScale M J ≤ N`, the pole-corrected principal value at a report stage is at least
`1/(8·M)` in absolute value and its logarithmic derivative is at most
`8·M·derivativeCap M J`. -/
theorem principal_guard (M J u S H i r N : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hi₁ : Γ ⊢[PRAAx] le S (two*i)) (hi₂ : Γ ⊢[PRAAx] le i (num 4*S))
    (hr : Γ ⊢[PRAAx] le r (two*(S*H)))
    (hN : Γ ⊢[PRAAx] le (collarScale M J) N)
    (near : Γ ⊢[PRAAx] withinAxis S H i r N) :
    let z := centeredVertex J S H i r
    let C := source M J (reportStage M J u)
    Γ ⊢[PRAAx] lower (evaluate C z) one (poleDenominator M) ⋏
      bounded (qmul (GaussianRationalHornerDerivative.evaluate C z) (reciprocal (evaluate C z)))
        (derivativeCap M J*poleDenominator M) one := by
  intro z C
  let B := poleDenominator M
  let D := collarScale M J
  let c := centeredVertex J one zero one zero
  let k := reportStage M J u
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 7)) hM
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hB (Common.one_le_succ _)
  have hNpos : Γ ⊢[PRAAx] le one N := le_trans hD hN
  have dz : Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded z c one D :=
    distance_radius_mono_den hD hN (distance_to_axis J S H i r N hS hNpos near)
  have zs : Γ ⊢[PRAAx] bounded z (PrincipalRightUniformDerivative.innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap J S H i r hS hi₁ hi₂
      (le_congr (.eqRefl _) (by ipra_ring) hr) hH
  have cs : Γ ⊢[PRAAx] bounded c (PrincipalRightUniformDerivative.innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap J one zero one zero (le_refl _)
      (le_congr (.eqRefl _) (Common.mul_one_right two).eqSymm Common.one_le_two)
      (le_of_eq_add (d := num 3) (by ipra_ring)) (zero_le _) (zero_le _)
  have zc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z :=
    canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have cc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical c :=
    canonical_pair _ _ (normalize_well_formed _ _ (le_refl one))
      (normalize_well_formed _ _ (le_refl one))
  have dist := scheduled_distance M J k c z D hM cs zs cc zc hD dz
  have pay : Γ ⊢[PRAAx] le (valueCap M J*B) (one*D) :=
    le_congr (mul_comm _ _) (one_mul _).eqSymm (mul_le_mul_left B (le_succ_self _))
  have err := distance_symmetric _ _ _ _ hB (distance_radius_mono _ _ _ _ one B hD hB pay dist)
  have atPole : Γ ⊢[PRAAx] centerValue M J k ≐ evaluate C c :=
    evaluate_congr (.eqRefl _) (pole_point_eq_vertex J)
  have floor : Γ ⊢[PRAAx] lower (evaluate C c) (two+one) B :=
    lower_congr atPole (by ipra_ring) (.eqRefl _)
      (stored_pole_lower M J (reportLength u) hM (report_length_large u))
  have lo : Γ ⊢[PRAAx] lower (evaluate C z) one B :=
    lower_weaken _ one B two B hB hB (mul_le_mul_right B Common.one_le_two)
      (lower_after_error _ _ two one B (le_refl _) hB floor err)
  have inv := inverse_bound (evaluate C z) one B (le_refl _) hB lo
  have der := scheduled_derivative_bounded M J k z hM zs
  exact .andI lo (bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
    (bounded_product _ _ (derivativeCap M J) one B one (le_refl _) (le_refl _) der inv))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalGuard
