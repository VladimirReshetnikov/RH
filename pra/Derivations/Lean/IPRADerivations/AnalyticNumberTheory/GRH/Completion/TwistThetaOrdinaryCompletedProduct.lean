import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryCompletedTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRationalTargetGamma
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPrefixProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripGammaCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripBoundaryInputs

/-! The literal rational target supplies the completed-product alternative
using the stored residual, the stored mollifier, and native Gamma comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCompletedProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (evaluate positive_product qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binary_length_correct)
open TwistChoiceCount (gammaExponent)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryDirichletPrefix (powerPrefix)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaOrdinaryStoredResidual (storedGamma storedResidual stored_residual_at)
open TwistThetaOrdinaryUniformRight (uniformSchedule storedPolynomials)
open TwistThetaRightGammaUniformWindow (factorCap)
open TwistThetaStripBoundaryInputs (boundaryRadius)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripGammaWindow (stripFactorObservation)
open TwistThetaStripMollifierVertex (phaseNumerator phaseDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem product_payments (X t h : PTm n)
    (hX : Γ ⊢[PRAAx] le two X) (scale : Γ ⊢[PRAAx] le (X*X*(X*X)) t)
    (cap : Γ ⊢[PRAAx] le (factorCap h) X) :
    let S := X*X
    let C := S+num 3
    Γ ⊢[PRAAx] le (C*num 4*S) (accuracyDenominator t) ⋏
      (le (C*two*S) (accuracyDenominator t) ⋏
      (le ((one*(one+factorCap h)+factorCap h*one)*S) (two*t) ⋏
        le ((num 4*succ (boundaryRadius (num 33) (num 26)))*S) (pw two (num 20)*S))) := by
  intro S C
  have hX₁ : Γ ⊢[PRAAx] le one X := le_trans Common.one_le_two hX
  have hS : Γ ⊢[PRAAx] le one S := positive_product X X hX₁ hX₁
  have c : Γ ⊢[PRAAx] le C (num 4*S) := by
    have z := mul_le_mul_left (num 3) hS
    dsimp only [C]
    ipra_le sl z using ring
  have full : Γ ⊢[PRAAx] le (C*num 4*S) (num 16*t) := by
    have z := mul_le_mul_right (num 4*S) c
    have term : Γ ⊢[PRAAx] le (num 16*S*S) (num 16*t) :=
      le_congr (by dsimp only [S]; ipra_ring) (.eqRefl _) (mul_le_mul_left (num 16) scale)
    exact le_trans (le_congr (by dsimp only [C]; ipra_ring) (by ipra_ring) z) term
  have paid : Γ ⊢[PRAAx] le (num 16*t) (accuracyDenominator t) := by
    ipra_le! using [accuracyDenominator, TwistThetaRightProductAssembly.productError]
  have half : Γ ⊢[PRAAx] le (C*two*S) (C*num 4*S) :=
    mul_le_mul_right S (mul_le_mul_left C (by ipra_le!))
  have size : Γ ⊢[PRAAx] le (one+two*X) (two*S) := by
    have z := mul_le_mul_left X hX
    have j : Γ ⊢[PRAAx] le (X+one) S := by
      have s := add_le_add₂ (le_refl X) hX₁
      exact le_trans (le_congr (.eqRefl _) (by ipra_ring) s) z
    have l := mul_le_mul_left two j
    exact le_trans (le_of_eq_add (d := one) (by ipra_ring)) l
  have capSum : Γ ⊢[PRAAx] le (one*(one+factorCap h)+factorCap h*one) (one+two*X) := by
    have c₂ := mul_le_mul_left two cap
    ipra_le sl c₂ using ring
  have gamma : Γ ⊢[PRAAx] le ((one*(one+factorCap h)+factorCap h*one)*S) (two*t) :=
    le_trans (mul_le_mul_right S (le_trans capSum size))
      (le_congr (by dsimp only [S]; ipra_ring) (.eqRefl _) (mul_le_mul_left two scale))
  have final : Γ ⊢[PRAAx] le (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)) := by
    have power : Γ ⊢[PRAAx] pw two (num 20) ≐ num 1048576 := pw_numeral 2 20
    have twoK : Γ ⊢[PRAAx] num 4*succ (boundaryRadius (num 33) (num 26)) ≐ num 8080 := by
      unfold boundaryRadius
      ipra_ring
    exact le_congr twoK.eqSymm power.eqSymm (by ipra_le!)
  exact .andI (le_trans full paid) (.andI (le_trans half (le_trans full paid))
    (.andI gamma (mul_le_mul_right S final)))

/-- Replacing both Gamma factors at the original rational target leaves the
primitive lower-bound alternative with the original target clock. -/
theorem completed_product_at_target (d X t z Y h A D : PTm n) (B : ZT n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d))
    (hX : Γ ⊢[PRAAx] le two X) (scale : Γ ⊢[PRAAx] le (X*X*(X*X)) t)
    (cap : Γ ⊢[PRAAx] le (factorCap h) X)
    (hD : Γ ⊢[PRAAx] le one D) (wide : Γ ⊢[PRAAx] le h Y)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    let C := X*X+num 3
    let J := uniformSchedule t z Y C
    let x := node A B D
    let p := powerPrefix J.columns (succ d) J.rowClock (phaseNumerator A D B) (phaseDenominator D)
    let m := evaluate (storedPolynomials d t z Y C).2 x
    let g := stripFactorObservation J.gammaPrecision h A D one B
    (Γ ⊢[PRAAx] bounded m C one) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedResidual d t z Y C) x)
      (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)*(X*X))) →
    (Γ ⊢[PRAAx] lower g one (pw two (gammaExponent (factorHeight h))) ⋏
      (lower p one one ⋎ distanceBounded (qmul g (qmul p m)) (qmul g g) (num 16) (X*X))) := by
  intro C J x p m g hm hr
  let P := J.accuracyDenominator
  let a := J.gammaPrecision
  let S := X*X
  let G := evaluate (storedGamma t z Y C) x
  have hX₁ := le_trans Common.one_le_two hX
  have hS : Γ ⊢[PRAAx] le one S := positive_product X X hX₁ hX₁
  have ht := le_trans (positive_product S S hS hS) scale
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ _
  have h₂t : Γ ⊢[PRAAx] le one (two*t) := positive_product two t Common.one_le_two ht
  have hrD : Γ ⊢[PRAAx] le one (pw two (num 20)*S) := positive_product _ _ (unit_positive (num 20)) hS
  have hor := le_trans hB (mul_le_mul_right D wide)
  have full := TwistThetaOrdinaryCompletedTarget.stored_completed_prefix d t z Y C A D B prime ht hD hA hor
  have localGamma := TwistThetaStripGammaRadiusTransfer.strip_factor_at_local_height a Y h A D one B
    hD hA hor hB (le_refl one)
  have compact := distance_triangle_same _ _ _ _ _ _ (unit_positive a) full.andE₂.andE₁ localGamma.andE₁
  have stored := TwistThetaOrdinaryRationalTargetGamma.stored_gamma_at_rational t z Y h C A D one B
    ht hD (le_refl one) hA hB wide
  have capg := TwistThetaStripGammaCap.strip_factor_cap a h A D one B hD hA hB (le_refl one)
  have capG : Γ ⊢[PRAAx] bounded G (one+factorCap h) one :=
    norm_from_distance_same (le_refl one) (distance_radius_mono_den (le_refl one) h₂t stored.andE₁) capg
  have residual := bound_congr (stored_residual_at d t z Y C x) (.eqRefl _) (.eqRefl _) hr
  ipra_rcases product_payments X t h hX scale cap as ⟨pay₀,pay₁,pay₂,pay₃⟩
  have clock : Γ ⊢[PRAAx] le P (unit a) := (binary_length_correct P).andE₁
  exact .andI localGamma.andE₂ (TwistThetaOrdinaryPrefixProduct.product_or_large_prefix
    (evaluate (storedPolynomials d t z Y C).1 x) p m G _ g C (one+factorCap h) (factorCap h) S
    (num 4) P two (unit a) one (two*t) _ _ hS hP (unit_positive a) h₂t hrD hm capG capg
    full.andE₁ (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) compact)
    stored.andE₁ residual pay₀ (le_trans pay₁ clock) pay₂ pay₃)

#print axioms completed_product_at_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCompletedProduct
