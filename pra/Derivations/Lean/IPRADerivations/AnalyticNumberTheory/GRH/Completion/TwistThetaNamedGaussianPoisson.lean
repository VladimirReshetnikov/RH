import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenGaussianTails
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianCofinalClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianNormalizationPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNamedGaussianBilateral

/-! A finite, cofinal Poisson comparison for the literal unweighted
even Gaussian. The two external prefixes are fixed before choosing
the rational square normalization and the native Fejér grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNamedGaussianPoisson

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierCofinalTransform (initialReference)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaFejerCesaro (bilateral)
open TwistThetaFejerCofinalInputs (accuracy modes)
open TwistThetaFejerCofinalPrefix (tolerance reciprocalHead reciprocalPrefix cofinal_gaussian_prefix)
open TwistThetaFejerCofinalSeam (gaussianGrid resolution scheduledSeam)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaFrozenGaussianTails (massCap parameters_positive spatial_tail reciprocal_tail)
open TwistThetaGaussianCofinalClocks (cofinal_clocks spatial_head_covers reciprocal_head_covers reciprocal_head_funded)
open TwistThetaGaussianNormalizationPayment (spatialCost reciprocalCost spatial_paid reciprocal_paid)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaGaussianUniformCoefficientBudget (spatialError reciprocalError reciprocalUnits coefficient_units_positive reciprocal_units_positive)
open TwistThetaNamedGaussianBilateral (body scaledBody data spatial_prefix reciprocal_prefix)
open TwistThetaPeriodizedCofinalFourier (piClock)
open TwistThetaReciprocalGaussianCoefficient (coefficientUnits)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def retained (s L : PTm n) : PTm n := succ ((num 18*(L*L)+num 64*massCap L)*unit s)

def payment (s U V x L : PTm n) : PTm n :=
  let N := retained s L
  N+(one+two*N)*unit s*(spatialCost (U*N) x+reciprocalCost (V*N) x L)

def snapshot (s U V x L : PTm n) : PTm n := exponent (payment s U V x L) zero

def gridAddress (s U V x L : PTm n) : PTm n := exponent (payment s U V x L) s

def evaluationClock (s U V x L : PTm n) : PTm n :=
  let h := snapshot s U V x L
  let a := numerator h U
  let b := denominator h V
  let c := a*a
  let d := b*b
  let t := gridAddress s U V x L
  (gaussianGrid (tolerance t c d) c d x).clock

set_option maxHeartbeats 900000 in
/-- A common sampled clock gives a dyadic comparison of the actual
Gaussian at physical time (U/V)² and the scaled reciprocal Gaussian. -/
theorem named_gaussian_poisson (s U V x y L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (ordered : Γ ⊢[PRAAx] le U V) (range : Γ ⊢[PRAAx] le V (L*U)) :
    let N := retained s L
    let p := evaluationClock s U V x L
    Γ ⊢[PRAAx] distanceBounded (bilateral body N (data p U V x))
      (bilateral scaledBody N (pairT (fraction V U) (data p V U x))) (num 22) (unit s) := by
  intro N p
  let B := payment s U V x L
  let W := (one+two*N)*unit s
  let C := spatialCost (U*N) x
  let D := reciprocalCost (V*N) x L
  let h := snapshot s U V x L
  let t := gridAddress s U V x L
  let a := numerator h U
  let b := denominator h V
  let c := a*a
  let d := b*b
  let A := tolerance t c d
  let J := modes A c d
  let g := gaussianGrid A c d x
  let R := resolution A c d x
  let K := g.height
  let M := reciprocalHead t c d
  let q := piClock (accuracy A c d) J c d x
  let r := g.cutoff
  let S := unit s
  let X := monus K (succ N)
  let Y := monus M N
  let e := two*piNumerator q
  let b₀ := piDenominator q
  let z := initialReference r c d
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ _
  have hS : Γ ⊢[PRAAx] le one S := unit_positive _
  have hJ : Γ ⊢[PRAAx] le one J := Common.one_le_succ _
  have params := parameters_positive h U V hU hV
  have hc : Γ ⊢[PRAAx] le one c := params.andE₁
  have hd : Γ ⊢[PRAAx] le one d := params.andE₂
  have before : Γ ⊢[PRAAx] le s t := le_add_right _ _
  have hB : Γ ⊢[PRAAx] le B (unit h) :=
    le_congr ((congrMul (.eqRefl B) (pw_zero two)).eqTrans (Common.mul_one_right B)) (.eqRefl _) (query_budget B zero)
  have tB : Γ ⊢[PRAAx] le B (unit t) := by
    have small : Γ ⊢[PRAAx] le B (B*S) :=
      le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B hS)
    exact le_trans small (query_budget B s)
  have leftB : Γ ⊢[PRAAx] le (W*C) B := by
    change Γ ⊢[PRAAx] le (W*C) (N+W*(C+D))
    ipra_le 𝔞 N+𝔞 W*𝔞 D
  have rightB : Γ ⊢[PRAAx] le (W*D) B := by
    change Γ ⊢[PRAAx] le (W*D) (N+W*(C+D))
    ipra_le 𝔞 N+𝔞 W*𝔞 C
  have hN' : Γ ⊢[PRAAx] le N (unit t) := le_trans (le_add_right N _) tB
  have hβ : Γ ⊢[PRAAx] le B (rootDenominator h) :=
    le_trans hB (dyadic_monotone _ _ (le_trans (le_succ_self h) (le_succ_self (succ h))))
  have clocks := cofinal_clocks (Γ := Γ) t c d x
  have hq : Γ ⊢[PRAAx] le B (unit q) := le_trans tB (dyadic_monotone _ _ clocks.andE₂.andE₂)
  have hr : Γ ⊢[PRAAx] le B (unit r) := le_trans tB (dyadic_monotone _ _ clocks.andE₁)
  have hp : Γ ⊢[PRAAx] le B (unit p) := le_trans tB (dyadic_monotone _ _ clocks.andE₂.andE₁)
  have shapeK : Γ ⊢[PRAAx] K ≐ succ N+X := eq_add_of_le (spatial_head_covers t c d N x hd hN')
  have shapeM : Γ ⊢[PRAAx] M ≐ N+Y := eq_add_of_le (reciprocal_head_covers t c d N hc hN')
  have funded := TwistThetaFejerGaussianGridFunding.grid_funded (Γ := Γ) A c d x hd
  have hR : Γ ⊢[PRAAx] le one R := le_trans hJ funded.andE₁.andE₁
  have leftHour : Γ ⊢[PRAAx] le (two*c*((succ N+X)*(succ N+X))) (unit p) :=
    le_congr (congrMul (.eqRefl _) (congrMul shapeK shapeK)) (.eqRefl _) funded.andE₂.andE₁
  have keep : Γ ⊢[PRAAx] le (N+Y) J :=
    le_congr shapeM (.eqRefl _) (reciprocal_head_funded t c d)
  have rightHour : Γ ⊢[PRAAx] le (two*d*(J*J)) (unit p) :=
    TwistThetaFourierModeClock.mode_clock_paid (accuracy A c d) J c d x hd
  have hb₀ : Γ ⊢[PRAAx] le one b₀ := (pi_guard q).andE₁
  have he : Γ ⊢[PRAAx] le b₀ e := by
    have low : Γ ⊢[PRAAx] le (two*b₀) (piNumerator q) := (pi_guard q).andE₂
    change Γ ⊢[PRAAx] le b₀ (two*piNumerator q)
    ipra_le 2*sl low+3*𝔞 b₀
  have leftTail := spatial_tail p h U V R N X L hU hV hR hN range leftHour
  have rightTail := reciprocal_tail p r h U V e b₀ N Y J x L hU hV hb₀ he hN keep ordered range rightHour
  have leftRead : Γ ⊢[PRAAx] scheduledSeam A c d x ≐ GaussianFourierPeriodization.period p c d R (succ N+X) zero := by
    change Γ ⊢[PRAAx] GaussianFourierPeriodization.period p c d R K zero ≐ _
    ipra_congr (GaussianFourierPeriodization.period (var 0) (var 1) (var 2) (var 3) (var 4) zero : PTm 5)
      with [.eqRefl p, .eqRefl c, .eqRefl d, .eqRefl R, shapeK] using [GaussianFourierPeriodization.subst_period]
  have rightRead : Γ ⊢[PRAAx] reciprocalPrefix t c d x ≐ bilateral TwistThetaPeriodizedCofinalModels.body (N+Y)
      (TwistThetaPeriodizedCofinalModels.data p e b₀ c d z) := by
    change Γ ⊢[PRAAx] bilateral TwistThetaPeriodizedCofinalModels.body M (TwistThetaPeriodizedCofinalModels.data p e b₀ c d z) ≐ _
    ipra_congr (bilateral TwistThetaPeriodizedCofinalModels.body (var 0) (var 1) : PTm 2)
      with [shapeM, .eqRefl _] using [TwistThetaFejerCesaro.subst_bilateral]
  have leftPay : Γ ⊢[PRAAx] le (num 18*(L*L)*S) (one*N) := by
    change Γ ⊢[PRAAx] le (num 18*(L*L)*S) (one*succ ((num 18*(L*L)+num 64*massCap L)*S))
    ipra_le 1+64*𝔞 (massCap L)*𝔞 S
  have rightPay : Γ ⊢[PRAAx] le (num 64*massCap L*S) (one*N) := by
    change Γ ⊢[PRAAx] le (num 64*massCap L*S) (one*succ ((num 18*(L*L)+num 64*massCap L)*S))
    ipra_le 1+18*(𝔞 L)^2*𝔞 S
  have left := distance_radius_mono _ _ _ _ one S hN hS leftPay
    (distance_congr leftRead.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) leftTail)
  have right := distance_radius_mono _ _ _ _ one S hN hS rightPay
    (distance_congr rightRead.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) rightTail)
  have native := distance_radius_mono _ _ _ _ (num 12) S (unit_positive t) hS
    (mul_le_mul_left _ (dyadic_monotone _ _ before)) (cofinal_gaussian_prefix t c d x y hc hd)
  have spatial := spatial_prefix p h q U V N x hV
  have reciprocal := reciprocal_prefix p r h q U V N x L hU hV range
  have payL := spatial_paid p h q (U*N) x W (le_trans leftB hβ) (le_trans leftB hq) (le_trans leftB hp)
  have payR := reciprocal_paid p r h q (V*N) x L W (le_trans rightB hβ) (le_trans rightB hB)
    (le_trans rightB hr) (le_trans rightB hq) (le_trans rightB hp)
  have headL : Γ ⊢[PRAAx] le (((one+two*N)*spatialError p h q (U*N) x)*S) (num 3*coefficientUnits p h q) :=
    le_congr (by unfold W; ipra_ring) (.eqRefl _) payL
  have headR : Γ ⊢[PRAAx] le (((one+two*N)*reciprocalError p r h q (V*N) x L)*S) (num 5*reciprocalUnits p r h q) :=
    le_congr (by unfold W; ipra_ring) (.eqRefl _) payR
  have first := distance_symmetric _ _ _ _ hS
    (distance_radius_mono _ _ _ _ _ _ (coefficient_units_positive p h q) hS headL spatial)
  have second := distance_symmetric _ _ _ _ hS left
  have fifth := distance_radius_mono _ _ _ _ _ _ (reciprocal_units_positive p r h q) hS headR reciprocal
  have join := distance_triangle_same _ _ _ _ _ _ hS first second
  have join := distance_triangle_same _ _ _ _ _ _ hS join native
  have join := distance_triangle_same _ _ _ _ _ _ hS join right
  have join := distance_triangle_same _ _ _ _ _ _ hS join fifth
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) join

#print axioms named_gaussian_poisson

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNamedGaussianPoisson
