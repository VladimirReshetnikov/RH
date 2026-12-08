import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelLipschitz
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHeadBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernelCircleAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# From a point of the disk about the pole to a nearby point

The pole is `c = centeredVertex J one zero one zero`, `z` and `z'` are canonical Gaussian
rationals with `|z' - z| ≤ S/E`, and `1/Q` is a common accuracy.

* `newman_function_transfer`: if `|z - c| ≤ 1/(2·R)`, `|z' - c| ≤ 1/R`,
  `R ≥ scheduledRadius (M^e) N + principalRadius M J`, `2·(2·R)·S ≤ E`, and

      diskCap M e J N · Q ≤ 2^(K+1),      8·(2·R)·(1 + 2·diskCap M e J N)·S · Q ≤ E,

  then the values of the function of Newman's method at `z` and `z'` differ by at most `3/Q`.
  The steps are `PrimeWindowTowerModelNewman.newman_model_error` at both points and
  `PrimeWindowTowerModelLipschitz.newman_model_lipschitz`. The cap `K` occurs in the first
  payment only.
* `head_product_transfer`: if `|z - c| ≤ 1/2`, `|z' - c| ≤ 1`, `2·2·S ≤ E` and `m ≤ 2^B`, then

      |(z - c)·headTable(z) - (z' - c)·headTable(z')| ≤ 17·m·rowCap q B·S / E.

* `cancel_head`: `x·(h + t) + x·((-1)·h) = x·t` for Gaussian rationals.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferFunction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianNameArithmetic (product_distance sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (canonical evaluate qadd qmul)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerGuardStage (uniformStage)
open PrimeWindowTowerHeadBound (head_table_bounded head_table_lipschitz rowCap)
open PrimeWindowTowerHeadTable (headTable minusOne)
open PrimeWindowTowerModelBound (diskCap)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerModelLipschitz (newman_model_lipschitz)
open PrimeWindowTowerModelNewman (newman_model_error)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The function of Newman's method at two nearby points of the disk about the pole.** -/
theorem newman_function_transfer (M A e J k u N R K z z' S E Q : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z) (hz' : Γ ⊢[PRAAx] canonical z')
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one (two*R))
    (near' : Γ ⊢[PRAAx] distanceBounded z' (centeredVertex J one zero one zero) one R)
    (hE : Γ ⊢[PRAAx] le one E) (hQ : Γ ⊢[PRAAx] le one Q)
    (hstep : Γ ⊢[PRAAx] distanceBounded z' z S E)
    (hhalf : Γ ⊢[PRAAx] le (two*((two*R)*S)) E)
    (pay₁ : Γ ⊢[PRAAx] le (diskCap M e J N*Q) (unit (succ K)))
    (pay₂ : Γ ⊢[PRAAx]
      le ((num 8*((two*R)*(diskCap M e J N+(one+diskCap M e J N)))*S)*Q) E) :
    Γ ⊢[PRAAx] distanceBounded (newmanFunction M e J k (reportStage M J u) z)
      (newmanFunction M e J k (reportStage M J u) z') (num 3) Q := by
  have hR1 : Γ ⊢[PRAAx] le one R :=
    le_trans Common.one_le_two
      (le_trans (le_add_left two _) (le_trans (le_add_left (principalRadius M J) _) hR))
  have nearR : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one R := by
    ipra_radius_mono near
  have e₁ := newman_model_error M A e J k u N R K z hM h4 he level hN hk hk0 hz hR nearR
  have e₂ := newman_model_lipschitz M A e J k u N R K z z' S E hM h4 he level hN hk hk0 hz hz' hR
    near hE hstep hhalf
  have e₃ := newman_model_error M A e J k u N R K z' hM h4 he level hN hk hk0 hz' hR near'
  have hU : Γ ⊢[PRAAx] le one (unit (succ K)) := GaussianCoefficientNameBounds.unit_positive _
  have a₁ : Γ ⊢[PRAAx] distanceBounded (newmanFunction M e J k (reportStage M J u) z)
      (evaluate (PrimeWindowTowerModelNewman.newmanModel M e J k (reportStage M J u) K) z)
      one Q := by ipra_metric_chain [e₁] with [pay₁, hU] using [diskCap]
  have a₂ : Γ ⊢[PRAAx] distanceBounded
      (evaluate (PrimeWindowTowerModelNewman.newmanModel M e J k (reportStage M J u) K) z')
      (evaluate (PrimeWindowTowerModelNewman.newmanModel M e J k (reportStage M J u) K) z)
      one Q := by ipra_metric_chain [e₂] with [pay₂]
  have a₃ : Γ ⊢[PRAAx] distanceBounded (newmanFunction M e J k (reportStage M J u) z')
      (evaluate (PrimeWindowTowerModelNewman.newmanModel M e J k (reportStage M J u) K) z')
      one Q := by ipra_metric_chain [e₃] with [pay₁, hU] using [diskCap]
  ipra_metric_chain [a₁, a₂, a₃]

/-- **The head table times the displacement at two nearby points.** -/
theorem head_product_transfer (q l jm d c z z' B m S E : PTm n)
    (hm : Γ ⊢[PRAAx] le m (unit B))
    (hz : Γ ⊢[PRAAx] canonical z) (hz' : Γ ⊢[PRAAx] canonical z')
    (near : Γ ⊢[PRAAx] distanceBounded z c one (two*one))
    (near' : Γ ⊢[PRAAx] distanceBounded z' c one one)
    (hE : Γ ⊢[PRAAx] le one E)
    (hstep : Γ ⊢[PRAAx] distanceBounded z' z S E)
    (hhalf : Γ ⊢[PRAAx] le (two*((two*one)*S)) E) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (qsub z c) (evaluate (headTable q l jm d c m) z))
      (qmul (qsub z' c) (evaluate (headTable q l jm d c m) z'))
      (S*(m*rowCap q B)+one*(num 8*((two*one)*(m*rowCap q B))*S)) E := by
  have lip := distance_symmetric _ _ _ _ hE
    (head_table_lipschitz q l jm d c z z' B m S E hm hz hz' near hE hstep hhalf)
  have dx : Γ ⊢[PRAAx] distanceBounded (qsub z c) (qsub z' c) S E :=
    distance_congr (.eqRefl _) (.eqRefl _) (add_zero S) (.eqRefl _)
      (sum_distance z z' (qnegative c) (qnegative c) S zero E hE
        (distance_symmetric _ _ _ _ hE hstep) (distance_refl_zero (qnegative c) E hE))
  have nearOne : Γ ⊢[PRAAx] distanceBounded z c one one := by
    ipra_radius_mono near
  exact product_distance _ _ _ _ S _ E (m*rowCap q B) one hE dx lip
    (head_table_bounded q l jm d c z B m hm nearOne) near'

/-- **Cancellation of the head.** `x·(h + t) + x·((-1)·h) = x·t`. -/
theorem cancel_head (x h t : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul x (qadd h t)) (qmul x (qmul minusOne h)) ≐ qmul x t := by
  ipra_gauss_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferFunction
