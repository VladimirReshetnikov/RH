import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelLipschitzSubstitution

/-!
# The Lipschitz bound of the model of Newman's method

The pole is `c = centeredVertex J one zero one zero`, and `R ≥ scheduledRadius (M^e) N +
principalRadius M J`. `PrimeWindowTowerModelBound.newman_model_bounded` bounds the model by
`1 + 2·diskCap M e J N` at every canonical point of the disk `|z - c| ≤ 1/R`.

* `model_circle_values`: for `|z - c| ≤ 1/(2·R)` the model has that bound at every point
  `z + w/(2·R)`, `w` a Gaussian rational of absolute value `1`. This is the object-level
  statement `evaluatedCircle` for the model translated to `z`.
* `newman_model_lipschitz`: for canonical `z`, `w` with `|z - c| ≤ 1/(2·R)`, `|w - z| ≤ S/E` and
  `2·(2·R)·S ≤ E`,

      |newmanModel(w) - newmanModel(z)| ≤ 8·(2·R)·(1 + 2·diskCap M e J N)·S/E.

The other hypotheses are those of `newman_model_bounded`. The constant does not depend on the
stages `k`, `u` or on the cap `K`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelLipschitz

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GeneratedExponentTables (count subst_count)
open ChangedLevelGridMesh (subst_centeredVertex)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (canonical evaluate positive_product qadd qadd_canonical qmul)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (translated translation_evaluation)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle subst_unitCircle unitCircle)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeWindowNearOneDerivativeBound (circle_point)
open PrimeWindowNearOneVariation (difference_from_circle)
open PrimeWindowTowerContourReduction (modelDegree newman_model_length)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerGuardStage (uniformStage)
open PrimeWindowTowerModelBound (diskCap newman_model_bounded)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerModelLipschitzSubstitution
open PrimeWindowTowerModelNewman (newmanModel)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorEvaluationName (clock subst_clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The model on the circles of radius `1/(2·R)` in the half disk.** For `|z - c| ≤ 1/(2·R)`
the model is at most `1 + 2·diskCap M e J N` in absolute value at every point `z + w/(2·R)` with
`|w| = 1`. -/
theorem model_circle_values (M A e J k u N R K z : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one (two*R)) :
    Γ ⊢[PRAAx] evaluatedCircle
      (translated (newmanModel M e J k (reportStage M J u) K)
        (modelDegree M e J k (reportStage M J u) K) z)
      (radiusPoint one (two*R)) (diskCap M e J N+(one+diskCap M e J N)) one := by
  have hR1 : Γ ⊢[PRAAx] le one R :=
    le_trans Common.one_le_two
      (le_trans (le_add_left two _) (le_trans (le_add_left (principalRadius M J) _) hR))
  have hLen := newman_model_length (Γ := Γ) M e J k (reportStage M J u) K
  unfold evaluatedCircle
  ipra_enter [hc] with [hM,h4,he,level,hN,hk,hk0,hR,near,hR1,hLen] using
    [subst_unitCircle,subst_count,subst_clock,subst_length,subst_distanceBounded,
      subst_centeredVertex,subst_guardThreshold,subst_uniformStage,subst_scheduledRadius,
      subst_principalRadius,subst_diskCap,subst_reportStage,subst_newmanModel,
      subst_modelDegree]
  let w : PTm (n+1) := var 0
  let Δ := unitCircle w :: Γ.map Fm.shift
  let M' := Syn.shift M
  let e' := Syn.shift e
  let J' := Syn.shift J
  let k' := Syn.shift k
  let u' := Syn.shift u
  let N' := Syn.shift N
  let R' := Syn.shift R
  let K' := Syn.shift K
  let Z := Syn.shift z
  let C := newmanModel M' e' J' k' (reportStage M' J' u') K'
  let c := centeredVertex J' one zero one zero
  let t := qmul (radiusPoint one (two*R')) w
  have hNear : Δ ⊢[PRAAx] distanceBounded (qadd Z t) c one R' := circle_point Z w c R' hR1 near hc
  have cap := newman_model_bounded M' (Syn.shift A) e' J' k' u' N' R' K' (qadd Z t) hM h4 he level
    hN hk hk0 (qadd_canonical Z t) hR hNear
  exact bound_congr
    (translation_evaluation C (modelDegree M' e' J' k' (reportStage M' J' u') K') Z t hLen).eqSymm
    (.eqRefl _) (.eqRefl _) cap

/-- **The Lipschitz bound of the model.** For canonical `z`, `w` with `|z - c| ≤ 1/(2·R)`,
`|w - z| ≤ S/E` and `2·(2·R)·S ≤ E`, the values of the model at `w` and `z` differ by at most
`8·(2·R)·(1 + 2·diskCap M e J N)·S/E`. -/
theorem newman_model_lipschitz (M A e J k u N R K z w S E : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z) (hw : Γ ⊢[PRAAx] canonical w)
    (hR : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) R)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one (two*R))
    (hE : Γ ⊢[PRAAx] le one E)
    (hstep : Γ ⊢[PRAAx] distanceBounded w z S E)
    (hhalf : Γ ⊢[PRAAx] le (two*((two*R)*S)) E) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (newmanModel M e J k (reportStage M J u) K) w)
      (evaluate (newmanModel M e J k (reportStage M J u) K) z)
      (num 8*((two*R)*(diskCap M e J N+(one+diskCap M e J N)))*S) E := by
  have hR1 : Γ ⊢[PRAAx] le one R :=
    le_trans Common.one_le_two
      (le_trans (le_add_left two _) (le_trans (le_add_left (principalRadius M J) _) hR))
  exact difference_from_circle (newmanModel M e J k (reportStage M J u) K)
    (modelDegree M e J k (reportStage M J u) K) z w (two*R) S E
    (diskCap M e J N+(one+diskCap M e J N))
    (newman_model_length M e J k (reportStage M J u) K) hz hw
    (positive_product _ _ Common.one_le_two hR1) hE hstep hhalf
    (model_circle_values M A e J k u N R K z hM h4 he level hN hk hk0 hR near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelLipschitz
