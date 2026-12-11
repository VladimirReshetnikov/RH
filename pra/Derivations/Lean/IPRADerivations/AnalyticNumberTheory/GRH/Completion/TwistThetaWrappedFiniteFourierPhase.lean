import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhaseConjugation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootConjugateComplement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaUnwrappedFourierPhase

/-! The original additive root samples and both signed rational
Fourier phases agree up to a shared explicit dyadic error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWrappedFiniteFourierPhase

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootConjugateComplement (complementary_root_residue conjugateBudget)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianFourierPhaseConjugation (phase_conjugate)
open GaussianFourierPhaseIncrement (phase)
open GaussianNamedInverseRate (rateNumerator rateDenominator)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianRationalConjugation (point point_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaFrozenFourierPhase (originalPhase frozen_fourier_phase)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaPiFrozenArgument (scaleRadius)
open TwistThetaUnwrappedFourierPhase (machin_unwrapped_phase)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def forwardBudget : PTm n := ((one+pw (num 3) (num 8)*two)+two)+num 3

/-- The phase freeze pays for the comparison clock. The rational
Fourier quadrature can then use any later observation clock. -/
theorem wrapped_forward_at (p s q h A P T x y : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hq : Γ ⊢[PRAAx] le s q)
    (cap : Γ ⊢[PRAAx] le A (T*P)) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (paid : Γ ⊢[PRAAx] le ((factor (scaleRadius (two*T) x)*(two*T))*unit s) (unit h)) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p P (rem A P))
      (phase false q (scaleRadius (two*T) x) ((two*A)*piNumerator h) (P*piDenominator h)) forwardBudget (unit s) := by
  let R := scaleRadius (two*T) x
  let K := factor R*(two*T)
  let U := unit s
  let H := unit h
  have hU := unit_positive (Γ := Γ) s
  have hH := unit_positive (Γ := Γ) h
  have hbig := GaussianNamedInverseRate.denominator_positive (unit h) s q hH
  have twoCap : Γ ⊢[PRAAx] le (two*A) ((two*T)*P) := le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two cap)
  have freeze := frozen_fourier_phase false s q h (two*A) P (two*T) x hP twoCap
  have narrow : Γ ⊢[PRAAx] distanceBounded (originalPhase false s (two*A) P (two*T) x)
      (phase false q R ((two*A)*piNumerator h) (P*piDenominator h)) (num 3) U := by
    apply distance_radius_mono _ _ (rateNumerator K H s q) (rateDenominator H s q) _ _ hbig hU ?_ freeze
    unfold rateNumerator rateDenominator K R H
    have grow := dyadic_monotone s q hq
    ipra_le (𝔞(unit s)*𝔞(unit q))*sl paid+𝔞(unit h)*𝔞(unit s)*sl grow
  exact distance_triangle_same _ _ _ _ _ _ hU (machin_unwrapped_phase p s A P T x y hP cap hp) narrow

theorem wrapped_forward (p s h A P T x y : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (cap : Γ ⊢[PRAAx] le A (T*P)) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (paid : Γ ⊢[PRAAx] le ((factor (scaleRadius (two*T) x)*(two*T))*unit s) (unit h)) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p P (rem A P))
      (phase false s (scaleRadius (two*T) x) ((two*A)*piNumerator h) (P*piDenominator h)) forwardBudget (unit s) :=
  wrapped_forward_at p s s h A P T x y hP (le_refl s) cap hp paid

/-- Conjugation supplies the negative phase at the same finite
cutoff, including the zero-residue case. -/
theorem wrapped_backward_at (p s q h A P T x y : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hq : Γ ⊢[PRAAx] le s q)
    (cap : Γ ⊢[PRAAx] le A (T*P)) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (paid : Γ ⊢[PRAAx] le ((factor (scaleRadius (two*T) x)*(two*T))*unit s) (unit h)) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p P (rem (monus P (rem A P)) P))
      (phase true q (scaleRadius (two*T) x) ((two*A)*piNumerator h) (P*piDenominator h))
      (conjugateBudget+forwardBudget) (unit s) := by
  let r := rem A P
  let R := scaleRadius (two*T) x
  let a := (two*A)*piNumerator h
  let b := P*piDenominator h
  have hU := unit_positive (Γ := Γ) s
  have hr := (div_mod_at (x := A) (Common.pos_of_one_le hP)).andE₂
  have hc := complementary_root_residue p P r s hP (le_of_lt hr) hp
  have hb : Γ ⊢[PRAAx] le one b := positive_product _ _ hP (pi_guard h).andE₁
  have conj := point_distance _ _ _ _ hU (wrapped_forward_at p s q h A P T x y hP hq cap hp paid)
  exact distance_triangle_same _ _ _ _ _ _ hU hc
    (distance_congr (.eqRefl _) (phase_conjugate q R a b hb).eqSymm (.eqRefl _) (.eqRefl _) conj)

theorem wrapped_backward (p s h A P T x y : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (cap : Γ ⊢[PRAAx] le A (T*P)) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (paid : Γ ⊢[PRAAx] le ((factor (scaleRadius (two*T) x)*(two*T))*unit s) (unit h)) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p P (rem (monus P (rem A P)) P))
      (phase true s (scaleRadius (two*T) x) ((two*A)*piNumerator h) (P*piDenominator h))
      (conjugateBudget+forwardBudget) (unit s) :=
  wrapped_backward_at p s s h A P T x y hP (le_refl s) cap hp paid

#print axioms wrapped_forward_at
#print axioms wrapped_backward_at

#print axioms wrapped_forward
#print axioms wrapped_backward

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWrappedFiniteFourierPhase
