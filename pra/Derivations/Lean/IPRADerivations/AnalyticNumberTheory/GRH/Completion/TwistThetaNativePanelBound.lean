import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPhasePrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelIntegralBound

/-! Pay native phase precision together with the original detector panel
and coefficient cutoff at each independently represented rational time. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativePanelBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalSquareRootBounds (square)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCoefficientPhaseTransfer (rowError)
open TwistThetaDetectorGrid (panelCount)
open TwistThetaDetectorPanelMass (add_fraction_same)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPanelIntegralBound (panelMesh panelPrecision integrand_time_order original_longer_theta_on_detector_panel)
open TwistThetaPanelIntegrand (detector_integrand_upper)
open TwistThetaPhasePrecision (phasePrecision phase_radius_paid)
open TwistThetaPhaseTransfer (theta_phase_transfer)
open TwistThetaTruncationAtNode (lowerSample)
open TwistThetaTruncationGrid (coefficientCutoff rootScale)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem error_value (T : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    let H := rootScale T
    Γ ⊢[PRAAx] multiply (fraction T one) (add (fraction (two+one) H) (fraction one H)) ≐
      fraction one (num 1024) := by
  intro H
  let k := num 4*T
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos with [hT] using [H, rootScale]
  have hk : Γ ⊢[PRAAx] le one k := by ipra_pos with [hT] using [k]
  have raw := (multiply_congr (.eqRefl _) (add_fraction_same (two+one) one H hH)).eqTrans
    (fraction_multiply T one (two+one+one) H (le_refl one) hH)
  have read : Γ ⊢[PRAAx] fraction (T*(two+one+one)) (one*H) ≐ fraction (one*k) (num 1024*k) :=
    fraction_congr (by dsimp only [k]; ipra_ring) (by dsimp only [H, k, rootScale]; ipra_ring)
  exact raw.eqTrans (read.eqTrans (fraction_rescale one (num 1024) k (by ipra_pos) hk))

/-- A later native coefficient observation uses the same literal left
coarse norm of the detector. The additional clock error brings the total
to `1/1024` per unit length, uniformly in the finite coefficient cutoff. -/
theorem native_integrand_on_detector_panel (f g : PTm 2) (L T S K panel prime A B j p q x y z s r : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (hB : Γ ⊢[PRAAx] le one B) (inside : Γ ⊢[PRAAx] lt panel (panelCount K T))
    (left : Γ ⊢[PRAAx] le ((K+panel)*B) (A*(T*K)))
    (right : Γ ⊢[PRAAx] le (A*(T*K)) (succ (K+panel)*B))
    (mesh : Γ ⊢[PRAAx] le (panelMesh (coefficientCutoff T) T z) K) (hj : Γ ⊢[PRAAx] le j one)
    (clockP : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) p)
    (clockQ : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes g (coefficientCutoff T+L) y)
    (phase : Γ ⊢[PRAAx] termsDistance f g (coefficientCutoff T+L) x y rowError (unit s))
    (shorter : Γ ⊢[PRAAx] le T S) (clock : Γ ⊢[PRAAx] le (phasePrecision S) s)
    (witness : Γ ⊢[PRAAx] rationalLE (square r)
      (weightedNorm (thetaSum f (coefficientCutoff T+L) (succ prime) A B j p x z) B A)) :
    let U := K+panel
    let V := T*K
    Γ ⊢[PRAAx] rationalLE r
      (add (multiply (lowerSample g (coefficientCutoff T) prime U V j q y z (rootScale T)) (fraction V U))
        (fraction one (num 1024))) := by
  intro U V
  let N := coefficientCutoff T
  let H := rootScale T
  let old := thetaSum g N (succ prime) U V j q y z
  let shrink := thetaSum g (N+L) (succ prime) A B j p y z
  let raw := thetaSum f (N+L) (succ prime) A B j p x z
  let fixed := multiply (lowerSample g N prime U V j q y z H) (fraction V U)
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos with [hK] using [U]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hT, hK] using [V]
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos with [hT] using [H, rootScale]
  have hN : Γ ⊢[PRAAx] le one (N+L) := by ipra_pos with [hT] using [N, coefficientCutoff]
  ipra_rcases (original_longer_theta_on_detector_panel g L T K panel prime A B j p q y z hT hK hB inside
    left right mesh hj clockP clockQ coef) as ⟨hA, fineScale, near⟩
  have shift := theta_phase_transfer f g (N+L) (succ prime) A B T j p x y z rowError (unit s)
    hN hB (unit_positive s) fineScale hj phase
  have pay : Γ ⊢[PRAAx] le ((two*(T*T)*rowError)*H) (two*unit s) :=
    le_congr (by dsimp only [H, rootScale]; ipra_ring) (by ipra_ring)
      (mul_le_mul_right two (phase_radius_paid T S s shorter clock))
  have phaseNear := distance_radius_mono raw shrink _ _ two H (unit_positive s) hH pay shift
  have nearby := distance_triangle_same raw shrink old two one H hH phaseNear near
  have floor : Γ ⊢[PRAAx] le V (T*U) := mul_le_mul_left T (le_add_right K panel)
  have cap := detector_integrand_upper g N prime U zero V T j q y z H raw (two+one) H r hV hT hH hH
    floor (sum_canonical _ _ _) nearby (transitive witness (integrand_time_order raw U V A B hU hA left))
  exact rationalLE_congr (.eqRefl _) (RationalAlgebra.add_congr (.eqRefl fixed) (error_value T hT)) cap

#print axioms native_integrand_on_detector_panel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativePanelBound
