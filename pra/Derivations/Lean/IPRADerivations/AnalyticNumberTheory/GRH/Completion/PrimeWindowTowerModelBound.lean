import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelNewman

/-!
# Bounds on the disk about the pole that do not depend on the stage

The point `z` is an arbitrary canonical Gaussian rational with `|z - c| ≤ 1/R`, where `c` is the
pole and `R ≥ scheduledRadius (M^e) N + principalRadius M J`. With `q = M^e` and

    diskCap M e J N = count q·(derivativeCap(q)·2·N) + derivativeCap M J·16·M,

* `log_derivative_bounded`: `|logDerivative q o J k z| ≤ derivativeCap(q)·2·N` for every
  nonprincipal ordinal `o < count q`;
* `character_sum_bounded_disk`: `|characterSum q J k z| ≤ count q·derivativeCap(q)·2·N`;
* `newman_function_bounded_disk`: `|newmanFunction M e J k (reportStage M J u) z| ≤ 1 + diskCap`;
* `newman_model_bounded`: `|evaluate (newmanModel M e J k (reportStage M J u) K) z| ≤
  1 + 2·diskCap`.

`PrimeWindowTowerNewmanFunction.newman_function_bounded` is the second-to-last statement at the
vertices of a mesh. The bounds here hold at every canonical point of the disk and depend neither
on the stages `k`, `u` nor on the cap `K`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_right)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (bounded_radius_mono_den unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric
  norm_from_distance_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (zero_body_sum)
open GaussianRationalHorner (canonical evaluate positive_product qzero)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product_one qone_bounded)
open GaussianReconstructionRoots (distance_zero_iff)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealLogDerivative (poleDenominator)
open PrimeWindowNearOneDerivativeBound (inverseRadius)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open PrimeWindowTowerCharactersSum (characterSum logDerivative quotientBody quotientData
  quotient_body_at)
open PrimeWindowTowerGuard (guardStage guardThreshold)
open PrimeWindowTowerGuardStage (guard_stage_le_uniform uniformStage)
open PrimeWindowTowerModelDefect
open PrimeWindowTowerModelNewman (newmanModel newman_function_shape newman_model_error)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator of the bounds: `count q·(derivativeCap(q)·2·N) + derivativeCap M J·16·M`,
`q = M^e`. -/
def diskCap (M e J N : PTm n) : PTm n :=
  count (pw M e)*(PrimeWindowNearOneDerivativeBound.derivativeCap (pw M e)*(two*N))+
    PrincipalRightUniformDerivative.derivativeCap M J*(two*poleDenominator M)

/-- **A nonprincipal logarithmic derivative on the disk.** -/
theorem log_derivative_bounded (M A e o J k N R z : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M e)))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (guardStage M e o J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] bounded (logDerivative (pw M e) o J k z)
      (PrimeWindowNearOneDerivativeBound.derivativeCap (pw M e)*(two*N)) one := by
  let q := pw M e
  have hN1 : Γ ⊢[PRAAx] le one N :=
    le_trans (Common.one_le_succ _) (le_trans (maximum_right _ _) hN)
  have hq : Γ ⊢[PRAAx] le one q := pw_one_le (le_of_lt hM) e
  have hRad : Γ ⊢[PRAAx] le one (inverseRadius q) :=
    positive_product _ _ Common.one_le_two (Common.one_le_succ _)
  have fit : Γ ⊢[PRAAx] le (inverseRadius q) R :=
    le_trans (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (inverseRadius q) Common.one_le_two))
      (le_trans (le_add_left (two*inverseRadius q) _) hR)
  have slope := PrimeWindowNearOneDerivativeBound.scheduled_derivative q o J k z hq ho hk0
    (distance_radius_mono_den hRad fit near)
  have inv := inverse_bound _ one (two*N) (le_refl one)
    (positive_product _ _ Common.one_le_two hN1)
    (scheduled_lower M A e o J k N R z hM h4 he ho level hN hk hk0 hz hR near)
  exact bounded_product_one (bounded_negative _ _ one (le_refl one) slope) inv

/-- **The nonprincipal part on the disk.** -/
theorem character_sum_bounded_disk (M A e J k N R z : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] bounded (characterSum (pw M e) J k z)
      (count (pw M e)*
        (PrimeWindowNearOneDerivativeBound.derivativeCap (pw M e)*(two*N))) one := by
  let q := pw M e
  let y := quotientData q J k z
  let B := PrimeWindowNearOneDerivativeBound.derivativeCap q*(two*N)
  let w := counterexample quotientBody (qzero : PTm 2) (count q) y y B one
  have terms : Γ ⊢[PRAAx] distanceBounded (sum quotientBody (count q) y)
      (sum (qzero : PTm 2) (count q) y) (count q*B) one := by
    refine sum_distance_of_counterexample quotientBody (qzero : PTm 2) (count q) y y B one
      (le_refl one) ?_
    let Δ := lt w (count q)::Γ
    have hw : Δ ⊢[PRAAx] lt w (count q) := Prf.hyp0
    have value : Δ ⊢[PRAAx] bounded (logDerivative q w J k z) B one :=
      log_derivative_bounded M A e w J k N R z hM.wk h4.wk he.wk hw level.wk hN.wk
        (le_trans (guard_stage_le_uniform M e w J one hw) hk.wk) hk0.wk hz.wk hR.wk near.wk
    have z0 : inst2 (qzero : PTm 2) w y = qzero := by simp [inst2]
    rw [z0]
    exact distance_congr (quotient_body_at w q J k z).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      ((distance_zero_iff _ _ _ (le_refl one)).iffMpr value)
  exact (distance_zero_iff _ _ _ (le_refl one)).iffMp
    (distance_congr (.eqRefl _) (zero_body_sum (count q) y) (.eqRefl _) (.eqRefl _) terms)

/-- **The function of Newman's method on the disk.** -/
theorem newman_function_bounded_disk (M A e J k u N R z : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] bounded (newmanFunction M e J k (reportStage M J u) z)
      (one+diskCap M e J N) one := by
  let x := qsub z (centeredVertex J one zero one zero)
  have hM1 : Γ ⊢[PRAAx] le one M := le_trans Common.one_le_two hM
  have hB : Γ ⊢[PRAAx] le one (poleDenominator M) :=
    positive_product _ _ (Common.one_le_succ (num 7)) hM1
  have hR₁ : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N) R := le_trans (le_add_right _ _) hR
  have hR₂ : Γ ⊢[PRAAx] le (principalRadius M J) R := le_trans (le_add_left _ _) hR
  have hR2 : Γ ⊢[PRAAx] le two R := le_trans (le_add_left two _) hR₂
  have hR1 : Γ ⊢[PRAAx] le one R := le_trans Common.one_le_two hR2
  have cs := character_sum_bounded_disk M A e J k N R z hM h4 he level hN hk hk0 hz hR₁ near
  have slope := PrincipalRightUniformDerivative.scheduled_derivative_bounded M J
    (reportStage M J u) z hM1 (inner_disk J z R hz hR2 near)
  have inv := inverse_bound _ one (two*poleDenominator M) (le_refl one)
    (positive_product _ _ Common.one_le_two hB) (principal_lower M J u R z hM1 hz hR₂ near)
  have pq := bounded_product_one (bounded_negative _ _ one (le_refl one) slope) inv
  have hx : Γ ⊢[PRAAx] bounded x one one := bounded_radius_mono_den (le_refl one) hR1 near
  have total := bounded_sum_one qone_bounded (bounded_product_one hx (bounded_sum_one cs pq))
  exact bound_congr (newman_function_shape M e J k (reportStage M J u) z).eqSymm
    (by unfold diskCap; ipra_ring) (.eqRefl _) total

/-- **The model on the disk.** The bound does not depend on the stages or on the cap `K`. -/
theorem newman_model_bounded (M A e J k u N R K z : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R) :
    Γ ⊢[PRAAx] bounded (evaluate (newmanModel M e J k (reportStage M J u) K) z)
      (diskCap M e J N+(one+diskCap M e J N)) one := by
  have err := newman_model_error M A e J k u N R K z hM h4 he level hN hk hk0 hz hR near
  have close := distance_radius_mono_den (le_refl one) (unit_positive (succ K))
    (distance_symmetric _ _ _ _ (unit_positive (succ K)) err)
  exact norm_from_distance_same (le_refl one) close
    (newman_function_bounded_disk M A e J k u N R z hM h4 he level hN hk hk0 hz hR near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelBound
