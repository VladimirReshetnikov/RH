import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftPowerAmplitude
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootRadialDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseQuadraticVariation
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.PowerTactics

/-! The low-bin estimate for the literal left contour kernel numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftLowBinNumerator

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPowerDifference (product_difference bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qsub_congr)
open ComplexPhaseQuadraticVariation (stepBudget stepDenominator sample_base_interval_linear)
open RetainedCrossedRootAmplitude (amplitude amplitude_le_later_add_rounding)
open RetainedCrossedRootRadialDifference
  (radialSample power_sample_radial radial_bound_from_amplitude radial_distance_from_amplitude)
open RetainedKernelDividedDifference (numerator)
open RetainedLeftPowerAmplitude (left_radial_amplitude_secant scaled_weight_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At the original left real part, the upward and downward drift of the
rounded radial amplitude fit the same cleared 8/5 secant budget. -/
private theorem radial_change (p y h L S C D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S)
    (hL : Γ ⊢[PRAAx] le (num 8*L) (num 3*S)) (small : Γ ⊢[PRAAx] le (num 8*h) y)
    (early : Γ ⊢[PRAAx] le (D*amplitude p (monus (two*S) L) S y) (y*C*unit p)) :
    let c := monus (two*S) L
    Γ ⊢[PRAAx] le (num 5*D*ad (amplitude p c S (y+h)) (amplitude p c S y))
      (num 8*h*C*unit p+num 10*D*pw (y+h) (num 3)) := by
  intro c
  let Y := y+h
  let A := amplitude p c S Y
  let B := amplitude p c S y
  let W := num 5*y
  let Z := W+num 8*h
  let T := num 8*h*C*unit p+num 10*D*pw Y (num 3)
  have cy : Γ ⊢[PRAAx] le y Y := le_add_right _ _
  have hZ : Γ ⊢[PRAAx] le Z (num 6*y) := by
    dsimp only [Z, W]
    ipra_le! with [small]
  refine .orE (le_total B A) ?_ ?_
  · let Δ := le B A :: Γ
    let e := monus A B
    have hBA : Δ ⊢[PRAAx] le B A := Prf.hyp0
    have abs : Δ ⊢[PRAAx] ad A B ≐ e := (congrAdd (.eqRefl _) hBA).eqTrans (add_zero _)
    have secant : Δ ⊢[PRAAx] le (W*A) (Z*(B+pw y (num 3))) :=
      left_radial_amplitude_secant p y h L S hy.wk hS.wk hL.wk small.wk
    have diff : Δ ⊢[PRAAx] le (W*e) (num 8*h*B+Z*pw y (num 3)) := by
      dsimp only [Z] at secant ⊢
      ipra_le! with [secant, congrMul (.eqRefl W) (eq_add_of_le hBA)]
    have rounding : Δ ⊢[PRAAx] le (D*(Z*pw y (num 3))) (y*(num 10*D*pw Y (num 3))) := by
      have hpw := Common.mul_le_mul (by ipra_le! with [hZ.wk] : Δ ⊢[PRAAx] le Z (num 10*y)) (pw_le_pw (num 3) cy.wk)
      ipra_le! with [mul_le_mul_left D hpw]
    have scaled : Δ ⊢[PRAAx] le (y*(num 5*D*e)) (y*T) := by
      dsimp only [W, T] at diff ⊢
      ipra_le! with [mul_le_mul_left D diff, mul_le_mul_left (num 8*h) early.wk, rounding]
    exact le_congr (congrMul (.eqRefl _) abs.eqSymm) (.eqRefl _) (Common.mul_cancel_le hy.wk scaled)
  · let Δ := le A B :: Γ
    let e := monus B A
    have hAB : Δ ⊢[PRAAx] le A B := Prf.hyp0
    have abs : Δ ⊢[PRAAx] ad A B ≐ e := (congrAdd hAB (.eqRefl _)).eqTrans (zero_add _)
    have hc : Γ ⊢[PRAAx] le c (num 3*S) := by ipra_le! with [Common.monus_le_self (two*S) L]
    have decrease : Δ ⊢[PRAAx] le B (A+pw Y (num 3)) :=
      amplitude_le_later_add_rounding p c S y Y hS.wk hy.wk cy.wk hc.wk
    have eBound : Δ ⊢[PRAAx] le e (pw Y (num 3)) := by
      dsimp only [e]
      ipra_le! with [eq_add_of_le hAB, decrease]
    change Δ ⊢[PRAAx] le (num 5*D*ad A B) (num 8*h*C*unit p+num 10*D*pw Y (num 3))
    ipra_le! with [mul_le_mul_left (num 5*D) eBound, congrMul (.eqRefl (num 5*D)) abs,
      zero_le (num 8*h*C*unit p), zero_le (num 5*D*pw Y (num 3))]

/-- The two dyadic payment inequalities suffice to absorb literal finite
rounding while retaining the original low-bin numerator budget. -/
theorem numerator_linear_bound (p y h L S a b C D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hL : Γ ⊢[PRAAx] le (num 8*L) (num 3*S)) (small : Γ ⊢[PRAAx] le (num 8*h) y)
    (height : Γ ⊢[PRAAx] le (num 8*ad a b) (S*y))
    (scale : Γ ⊢[PRAAx] le (pw y (num 3)*pw D (num 8)) (pw C (num 8)))
    (clock : Γ ⊢[PRAAx] le (num 64*y) (unit p))
    (radialRounding : Γ ⊢[PRAAx] le (num 64*D*pw (y+h) (num 3)) (h*C*unit p)) :
    Γ ⊢[PRAAx] bounded (numerator p y h L S a b)
      (h*C*(num 72*S+num 45*ad a b)) (num 40*S*D) := by
  let c := monus (two*S) L
  let Y := y+h
  let U := unit p
  let v := ad a b
  let A := radialSample p c S Y
  let B := radialSample p c S y
  let F := ComplexPhase.sample p Y b a S
  let G := ComplexPhase.sample p y b a S
  let E := num 40*S*D
  let P := stepDenominator p y S
  have hU := unit_positive (Γ := Γ) p
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hS, hD]
  have hP : Γ ⊢[PRAAx] le one P := by ipra_pos with [hS, hy, hU]
  have phaseGuard : Γ ⊢[PRAAx] le (num 8*Foundations.GapDecision.zabs (⟨b,a⟩ : ZT n)) (S*y) :=
    le_congr (congrMul (.eqRefl _) (add_comm _ _)) (.eqRefl _) height
  have phase := sample_base_interval_linear p y h b a S hy hS phaseGuard
  have early : Γ ⊢[PRAAx] le (D*amplitude p c S y) (y*C*U) := by
    have expand : Γ ⊢[PRAAx] D*amplitude p c S y ≐ (D*pw y two*rootWeight p c S y)*y :=
      (congrMul (.eqRefl _) (congrMul (pw_succ y two) (.eqRefl _))).eqTrans (by ipra_ring)
    exact le_congr expand.eqSymm (by ipra_ring) (mul_le_mul_right y (scaled_weight_bound p y L S C D hy hS hL scale))
  have weight := radial_bound_from_amplitude p c S y (y*C) D hD early
  let δ := ad (amplitude p c S Y) (amplitude p c S y)
  have changeBound := radial_change p y h L S C D hy hS hL small early
  have changePay : Γ ⊢[PRAAx] le (num 3*D*δ) (num 5*h*C*U) := by
    refine Common.mul_cancel_le (Common.one_le_succ (num 4)) ?_
    dsimp only [δ, Y, U]
    ipra_le! with [mul_le_mul_left (num 3) changeBound, radialRounding, zero_le (D*pw (y+h) (num 3))]
  have h3D : Γ ⊢[PRAAx] le one (num 3*D) := by ipra_pos with [hD]
  have drift := radial_distance_from_amplitude p c S Y y (num 5*h*C) (num 3*D) h3D changePay
  have h64 : Γ ⊢[PRAAx] le (num 64) U := by ipra_le! with [mul_le_mul_left (num 64) hy, clock]
  have h32 : Γ ⊢[PRAAx] le one (num 32) := Common.one_le_succ (num 31)
  have magnitude : Γ ⊢[PRAAx] bounded F (num 33) (num 32) :=
    bounded_radius_mono _ _ _ _ _ hU h32 (by ipra_le! with [h64])
      (ComplexPhaseMagnitude.sample_bound p Y b a S (.andI (le_trans hy (le_add_right _ _)) hS))
  have left : Γ ⊢[PRAAx] bounded (qmul (qsub A B) F) (num 70*S*h*C) E := by
    refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ h3D h32) hE ?_
      (bounded_product _ _ _ _ _ _ h3D h32 drift magnitude)
    dsimp only [E]
    ipra_le!
  have right : Γ ⊢[PRAAx] bounded (qmul B (qsub F G)) (h*C*(two*S+num 45*v)) E := by
    have raw := bounded_product _ _ _ _ _ _ hD hP weight phase
    have swap : Γ ⊢[PRAAx] stepBudget p y b a S ≐ num 9*v*U+num 16*(S*y) :=
      congrAdd (congrMul (congrMul (.eqRefl _) (add_comm _ _)) (.eqRefl _)) (.eqRefl _)
    have residual : Γ ⊢[PRAAx] le (num 640*y) (num 16*U) := by ipra_le! with [clock]
    let M := h*C*D*S*S*y
    let N := num 360*h*C*D*S*y*v*U
    have pay : Γ ⊢[PRAAx] le ((y*C*(h*stepBudget p y b a S))*E)
        ((h*C*(two*S+num 45*v))*(D*P)) := by
      refine le_congr ?_ ?_ (add_le_add_left N (mul_le_mul_left M residual))
      · exact (by dsimp only [N,M,E]; ipra_ring : Γ ⊢[PRAAx] N+M*(num 640*y) ≐
          (y*C*(h*(num 9*v*U+num 16*(S*y))))*E).eqTrans
            (congrMul (congrMul (.eqRefl _) (congrMul (.eqRefl _) swap.eqSymm)) (.eqRefl _))
      · dsimp only [N,M,P,stepDenominator]; ipra_ring
    exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD hP) hE pay raw
  have read : Γ ⊢[PRAAx] numerator p y h L S a b ≐ _ :=
    (qsub_congr (power_sample_radial p Y L S a b) (power_sample_radial p y L S a b)).eqTrans
      (product_difference A B F G)
  refine bound_congr read.eqSymm ?_ (.eqRefl _) (bounded_sum_same _ _ _ _ E hE left right)
  dsimp only [v]
  ipra_ring

/-- A dyadic enclosure of the later endpoint gives a finite cofinal
precision for the rounded low-bin estimate. -/
theorem clock_of_dyadic_endpoint (p Y T : PTm n)
    (endpoint : Γ ⊢[PRAAx] le Y (unit (two*T)))
    (clock : Γ ⊢[PRAAx] le (num 6+num 6*T) p) :
    Γ ⊢[PRAAx] le (num 64*pw Y (num 3)) (unit p) := by
  have pow : Γ ⊢[PRAAx] unit (num 6+num 6*T) ≐ num 64*pw (unit (two*T)) (num 3) := by
    unfold unit
    ipra_pow_eq
  exact le_trans (le_congr (.eqRefl _) pow.eqSymm (mul_le_mul_left (num 64) (pw_le_pw (num 3) endpoint)))
    (pw_le_pw_exp (Common.one_le_succ one) clock)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftLowBinNumerator
