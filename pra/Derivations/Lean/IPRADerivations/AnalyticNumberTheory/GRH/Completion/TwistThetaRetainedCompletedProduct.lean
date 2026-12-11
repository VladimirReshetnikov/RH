import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedEulerTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedReportTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedDirichletPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryCompletedProduct

/-! Recover the native Dirichlet prefix alternative from the stored
residual. The phase transfer is paid before the split on the norm of the
native prefix, so the small-prefix case uses the same error budget. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedCompletedProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (evaluate positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binary_length_correct)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open TwistChoiceCount (gammaExponent)
open TwistThetaOrdinaryUniformRight (uniformSchedule)
open TwistThetaRetainedCompactSchedule (detectorBits)
open TwistThetaStripBoundaryInputs (boundaryRadius)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripGammaWindow (stripFactorObservation)
open TwistThetaCharacterAmplitudes (characterBody)
open TwistThetaGammaStripChart (radius factorHeight)
open TwistThetaOrdinaryCompletedProduct (product_payments)
open TwistThetaOrdinaryCompletedTarget (stored_completed_dirichlet)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaRetainedPrimitiveData (thetaParity data theta_parity_le_one selected_amplitudes)
open TwistThetaRetainedStoredResidual (storedGamma storedResidual stored_residual_at)
open TwistThetaRetainedStoredRight (storedPolynomials)
open TwistThetaRightGammaUniformWindow (factorCap)
open TwistThetaStripMollifierVertex (phaseNumerator phaseDenominator vertex_guards)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem phase_payment (X t h : PTm n)
    (hX : Γ ⊢[PRAAx] le two X) (scale : Γ ⊢[PRAAx] le (X*X*(X*X)*X) t)
    (cap : Γ ⊢[PRAAx] le (factorCap h) X) :
    let S := X*X
    let C := S+num 3
    Γ ⊢[PRAAx] le (C*(num 4+(two+factorCap h)*one)*S) (accuracyDenominator t) := by
  intro S C
  have hX₁ := le_trans Common.one_le_two hX
  have hS := positive_product _ _ hX₁ hX₁
  have hC : Γ ⊢[PRAAx] le C (num 4*S) := by ipra_le! with [hS] using [C,S]
  have cost : Γ ⊢[PRAAx] le (num 4+(two+factorCap h)*one) (num 4*X) := by
    ipra_le! with [cap,hX]
  have total := mul_le_mul_right S (Common.mul_le_mul hC cost)
  have paid : Γ ⊢[PRAAx] le (num 16*t) (accuracyDenominator t) := by
    ipra_le! using [accuracyDenominator, TwistThetaRightProductAssembly.productError]
  exact le_trans (le_trans total (le_congr (by unfold S; ipra_ring) (.eqRefl _)
    (mul_le_mul_left (num 16) scale))) paid

/-- For every retained ordinal, either its native prefix already has
unit norm from below or its completed product with the stored mollifier
is within 16/X² of the square of the local Gamma observation. -/
theorem completed_product_at_target (d Q o s X t z Y h A D : PTm n) (B : ZT n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (large : Γ ⊢[PRAAx] le (num 128) t) (bits : Γ ⊢[PRAAx] le (detectorBits t) s)
    (hX : Γ ⊢[PRAAx] le two X) (scale : Γ ⊢[PRAAx] le (X*X*(X*X)*X) t)
    (cap : Γ ⊢[PRAAx] le (factorCap h) X) (hD : Γ ⊢[PRAAx] le one D)
    (wide : Γ ⊢[PRAAx] le h Y) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    let C := X*X+num 3
    let J := uniformSchedule t z Y C
    let x := node A B D
    let p := TwistThetaRetainedEulerTarget.value Q o (succ d) t z Y C A D B
    let m := evaluate (storedPolynomials d Q o s t z Y C).2 x
    let g := stripFactorObservation J.gammaPrecision h A D (thetaParity Q o) B
    (Γ ⊢[PRAAx] bounded m C one) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedResidual d Q o s t z Y C) x)
      (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)*(X*X))) →
    (Γ ⊢[PRAAx] lower g one (pw two (gammaExponent (factorHeight h))) ⋏
      (lower p one one ⋎ distanceBounded (qmul g (qmul p m)) (qmul g g) (num 16) (X*X))) := by
  intro C J x p m g hm hr
  let j := thetaParity Q o
  let P := J.accuracyDenominator
  let a := J.gammaPrecision
  let S := X*X
  let G := evaluate (storedGamma j t z Y C) x
  let F := evaluate (storedPolynomials d Q o s t z Y C).1 x
  have hX₁ := le_trans Common.one_le_two hX
  have hS : Γ ⊢[PRAAx] le one S := positive_product X X hX₁ hX₁
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ _
  have h₂t : Γ ⊢[PRAAx] le one (two*t) := positive_product two t Common.one_le_two ht
  have hrD : Γ ⊢[PRAAx] le one (pw two (num 20)*S) := positive_product _ _ (unit_positive (num 20)) hS
  have hor := le_trans hB (mul_le_mul_right D wide)
  have hj := theta_parity_le_one (Γ := Γ) Q o
  have amp := (selected_amplitudes Q o s J.columns (Common.pos_of_one_le hQ) ho).andE₁
  have full := stored_completed_dirichlet characterBody d j (data Q o s) t z Y C A D B hj amp ht hD hA hor
  have localGamma := TwistThetaStripGammaRadiusTransfer.strip_factor_at_local_height a Y h A D j B
    hD hA hor hB hj
  have compact := distance_congr (.eqRefl _) (.eqRefl _) (show Γ ⊢[PRAAx] one+one ≐ two by ipra_ring)
    (.eqRefl _) (distance_triangle_same _ _ _ _ _ _ (unit_positive a) full.andE₂.andE₁ localGamma.andE₁)
  have stored := TwistThetaOrdinaryRationalTargetGamma.stored_gamma_at_rational_for_parity t z Y h C A D one j B
    ht hD (le_refl one) hA hB wide hj
  have capg := TwistThetaStripGammaCap.strip_factor_cap a h A D j B hD hA hB hj
  have capG : Γ ⊢[PRAAx] bounded G (one+factorCap h) one :=
    norm_from_distance_same (le_refl one) (distance_radius_mono_den (le_refl one) h₂t stored.andE₁) capg
  have kernel := norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) (unit_positive a) compact) capg
  have phase := TwistThetaRetainedDirichletPhase.prefix_distance Q o (succ d) s t z Y C
    (phaseNumerator A D B) (radius Y) (phaseDenominator D) hQ ho large bits
    (vertex_guards Y A D B hD hA hor).andE₂.andE₁
  have product := distance_triangle_same _ _ _ _ _ _ hP full.andE₁ (distance_mul_left_one hP kernel phase)
  have residual := bound_congr (stored_residual_at d Q o s t z Y C x) (.eqRefl _) (.eqRefl _) hr
  have fourth : Γ ⊢[PRAAx] le (S*S) t :=
    le_trans (le_congr (Common.mul_one_right (S*S)) (.eqRefl _) (mul_le_mul_left (S*S) hX₁)) scale
  ipra_rcases product_payments X t h hX fourth cap as ⟨_,pay₁,pay₂,pay₃⟩
  have clock : Γ ⊢[PRAAx] le P (unit a) := (binary_length_correct P).andE₁
  exact .andI localGamma.andE₂ (TwistThetaOrdinaryPrefixProduct.product_or_large_prefix
    F p m G _ g C (one+factorCap h) (factorCap h) S (num 4+(two+factorCap h)*one) P
    two (unit a) one (two*t) _ _ hS hP (unit_positive a) h₂t hrD hm capG capg
    product compact stored.andE₁ residual (phase_payment X t h hX scale cap) (le_trans pay₁ clock) pay₂ pay₃)

#print axioms completed_product_at_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedCompletedProduct
