import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenKernelQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaFrozenCompact
import IPRADerivations.Core.OrderTactics

/-!
# The original compact fine Mellin sum recovers the native Gamma factor

The compact endpoints are chosen before freezing Pi. The actual fine
mesh can then be any suitable multiple of the compact Euler mesh, at
independent observation clocks for each original evaluator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFineGammaFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerQuadraticKernelCompactName (lipschitz)
open GaussianEulerSquareKernel (doubled)
open GaussianFastValueCut (exponent query_budget)
open GaussianGammaEulerHeadLower (translated)
open GaussianGammaIntegralCutoffs (top)
open GaussianNameArithmetic (multiplyModulus)
open GaussianNamedInverseRate (rateNumerator rateDenominator rate_at denominator_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product ofGaussian qmul)
open GaussianRationalMetric (distanceBounded)
open TwistThetaFrozenKernelQuadrature (cellError original_fine_quadrature original_euler_mesh_distance)
open TwistThetaFrozenKernelUniformRows (rowError)
open TwistThetaGammaFrozenCompact (tailIndex timeDenominator timeWidth enclosing_source original_compact_factor_rate)
open TwistThetaGammaFrozenKernel (factorF factorData sampleError)
open TwistThetaGammaFrozenPiScale (numerator denominator)
open TwistThetaGammaFloor (gammaSample)
open TwistThetaGammaPiScale (scaleF scaleData scaleSample)
open TwistThetaRightRefinement (suffix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def referencePrecision (s : PTm n) : PTm n := s+num 3
def rowClock (s R E T : PTm n) : PTm n := exponent (T*(rowError R E T+two)) (referencePrecision s)
def factorClock (s w S D A : PTm n) : PTm n := exponent (sampleError w S D A) (referencePrecision s)
def piClock (s R E T w S D A x : PTm n) : PTm n :=
  TwistThetaGammaFrozenCompact.freezeClock (referencePrecision s) w S D A+
    TwistThetaGaussianFrozenDecay.frozenClock (rowClock s R E T) (T*T) x

private theorem paid_fine_error (s R E T S k H C : PTm n) (hC : Γ ⊢[PRAAx] le C (E*T))
    (hMesh : Γ ⊢[PRAAx] le ((T*lipschitz S E T (numerator k) (denominator k))*unit (referencePrecision s)) (E*H)) :
    Γ ⊢[PRAAx] le ((C*cellError (rowClock s R E T) R E T S k (E*H))*unit (referencePrecision s))
      (two*(E*((E*H)*unit (rowClock s R E T)))) := by
  let V := E*H
  let U := unit (referencePrecision s)
  let Q := unit (rowClock s R E T)
  let L := lipschitz S E T (numerator k) (denominator k)
  let M := rowError R E T+two
  have load : Γ ⊢[PRAAx] le ((T*M)*U) Q := query_budget (T*M) (referencePrecision s)
  have first : Γ ⊢[PRAAx] le (C*(M*V*U)) (E*V*Q) := le_trans (mul_le_mul_right (M*V*U) hC)
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (E*V) load))
  have displacement : Γ ⊢[PRAAx] le (T*L*U) V := hMesh
  have next : Γ ⊢[PRAAx] le (C*(L*Q*U)) (E*V*Q) := le_trans (mul_le_mul_right (L*Q*U) hC)
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (E*Q) displacement))
  change Γ ⊢[PRAAx] le ((C*(M*V+L*Q))*U) (two*(E*(V*Q)))
  exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ first next)

private theorem compact_observation (t p w S D A E T k : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source w S D A)
    (hE : Γ ⊢[PRAAx] le (timeDenominator (tailIndex t w S D A) A S) E)
    (hT : Γ ⊢[PRAAx] le (top (tailIndex t w S D A) A S) T)
    (hk : Γ ⊢[PRAAx] le (TwistThetaGammaFrozenCompact.freezeClock t w S D A) k)
    (hp : Γ ⊢[PRAAx] le t p) : Γ ⊢[PRAAx]
    distanceBounded (ap2 GaussianEulerQuadraticKernelCompactName.nameF t
      (GaussianEulerQuadraticKernelCompactName.data w S D (numerator k) (denominator k) one (timeWidth E T) E T))
      (ap2 factorF p (factorData w S D A)) (num 4) (unit t) := by
  let U := unit t
  let V := unit p
  have close := rate_at _ _ _ _ two (unit t) t p
    (original_compact_factor_rate t k w S D A E T hs hE hT hk)
  have hU := unit_positive (Γ := Γ) t
  have late : Γ ⊢[PRAAx] le U V := GaussianExponentialReference.unit_monotone hp
  exact distance_radius_mono _ _ _ _ _ _ (denominator_positive U t p hU) hU (by
    unfold rateNumerator rateDenominator
    have paid := mul_le_mul_right (U*U) late
    exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (num 3*U*U*V) paid)) close

private theorem literal_factor_sample (s p w S D A : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source w S D A)
    (hp : Γ ⊢[PRAAx] le (factorClock s w S D A) p) : Γ ⊢[PRAAx]
    distanceBounded (ap2 factorF p (factorData w S D A))
      (qmul (gammaSample w S D A p) (scaleSample S (ofGaussian w D) p))
      one (unit (referencePrecision s)) := by
  let x := scaleData S (ofGaussian w D)
  let y := GaussianGammaReciprocalInverse.gammaData w S D A
  let G := GaussianGammaReciprocalInverse.gammaF
  let M := multiplyModulus scaleF G x y
  have chart := hs.andE₁.andE₂.andE₁
  have hw : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (ofGaussian w D) S one := by
    apply GaussianRationalMetric.bounded_of_cleared _ w D S one chart.andE₁ (le_refl one)
      (GaussianRationalHorner.ofGaussian_represents w D chart.andE₁)
    exact le_congr (by ipra_ring) (by ipra_ring) chart.andE₂
  have gx := GaussianEulerIntegralGammaIdentification.original_gamma_regular w S D A hs
  have sx := TwistThetaGammaFrozenPiScale.scale_regular S (ofGaussian w D) hw
  have sample := GaussianNameRingLaws.multiply_sample_error scaleF G x y p sx gx
  have budget : Γ ⊢[PRAAx] le (sampleError w S D A*unit (referencePrecision s)) (unit p) :=
    le_trans (query_budget (sampleError w S D A) (referencePrecision s))
      (GaussianExponentialReference.unit_monotone hp)
  have budget' : Γ ⊢[PRAAx] le ((M+one)*unit (referencePrecision s)) (one*unit p) := by
    have below : Γ ⊢[PRAAx] le (M+one) (sampleError w S D A) :=
      le_of_eq_add (d := num 3) (by unfold sampleError M x y G; ipra_ring)
    exact le_congr (.eqRefl _) (by ipra_ring) (le_trans (mul_le_mul_right _ below) budget)
  exact distance_congr (.eqRefl _)
    (GaussianRationalPowerAlgebra.qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive p) (unit_positive (referencePrecision s)) budget' sample)

/-- The native right-endpoint suffix is within `2^(-s)` of the same
literal Gamma and Pi product used for the factor floor. The positive
mesh multiple can include the exact divisibility guards of a column. -/
theorem original_fine_gamma_factor (s k p q r g z R B w S D A j E T H M x : PTm n)
    (hz : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source z R B E)
    (hw : Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source w S D A)
    (hj : Γ ⊢[PRAAx] le j one)
    (he : Γ ⊢[PRAAx] ofGaussian (doubled w D) D ≐ ofGaussian (translated z B j) B)
    (hE : Γ ⊢[PRAAx] le (timeDenominator (tailIndex (referencePrecision s) w S D A) A S) E)
    (hT : Γ ⊢[PRAAx] le (top (tailIndex (referencePrecision s) w S D A) A S) T)
    (hk : Γ ⊢[PRAAx] le (piClock s R E T w S D A x) k)
    (hp : Γ ⊢[PRAAx] le (rowClock s R E T) p) (hq : Γ ⊢[PRAAx] le (rowClock s R E T) q)
    (hr : Γ ⊢[PRAAx] le (rowClock s R E T) r)
    (hr' : Γ ⊢[PRAAx] le (GaussianCompactRiemannName.precision (referencePrecision s) T) r)
    (hg : Γ ⊢[PRAAx] le (factorClock s w S D A) g)
    (hM : Γ ⊢[PRAAx] le one M)
    (hH : Γ ⊢[PRAAx] H ≐ M*GaussianCompactRiemannName.mesh (referencePrecision s)
      (lipschitz S E T (numerator k) (denominator k)) T)
    (hMesh : Γ ⊢[PRAAx] le ((T*lipschitz S E T (numerator k) (denominator k))*unit (referencePrecision s)) (E*H)) :
    let C := timeWidth E T
    Γ ⊢[PRAAx] distanceBounded (suffix one H (C*H) (E*H) j q x p z B)
      (qmul (gammaSample w S D A g) (scaleSample S (ofGaussian w D) g)) one (unit s) := by
  intro C
  let t := referencePrecision s
  let u := rowClock s R E T
  let V := E*H
  let U := unit t
  let L := lipschitz S E T (numerator k) (denominator k)
  have enclosing := enclosing_source k (tailIndex t w S D A) w S D A E T hw hE hT
  have compact := enclosing.andE₂.andE₁
  have hC := enclosing.andE₂.andE₂.andE₁
  have hE₀ := compact.andE₁.andE₁.andE₂.andE₁
  have bound := compact.andE₁.andE₂.andE₂
  have hC₀ : Γ ⊢[PRAAx] le C (E*T) := le_trans (le_add_left _ _) bound
  have hT₀ : Γ ⊢[PRAAx] le one T := le_trans (GaussianGammaIntegralCutoffs.top_positive _ _ _) hT
  have hH₀ : Γ ⊢[PRAAx] le one H := le_congr (.eqRefl _) hH.eqSymm
    (positive_product _ _ hM (GaussianCompactRiemannName.mesh_positive t L T))
  have hU := unit_positive (Γ := Γ) t
  have hPi : Γ ⊢[PRAAx] le (TwistThetaGammaFrozenCompact.freezeClock t w S D A) k :=
    le_trans (le_add_right _ _) hk
  have hPi' : Γ ⊢[PRAAx] le (TwistThetaGaussianFrozenDecay.frozenClock u (T*T) x) k :=
    le_trans (le_add_left _ _) hk
  have hGamma : Γ ⊢[PRAAx] le t g := le_trans (le_add_right _ _) hg
  have finite := original_fine_quadrature u k p q r z R B w S D j C E T H x
    hz compact hC hH₀ hT₀ hj he hPi' hp hq hr
  have den : Γ ⊢[PRAAx] le one (E*(V*unit u)) := by ipra_pos with [hE₀,hH₀,unit_positive (Γ := Γ) u] using [V]
  have F := distance_radius_mono _ _ _ _ two U den hU
    (paid_fine_error s R E T S k H C hC₀ hMesh) finite
  have mesh := original_euler_mesh_distance k t r w S D C E T H M compact hC hM hH hr'
  have hMeshSmall : Γ ⊢[PRAAx] le (num 3*U) (one*unit (t+num 6)) := by
    have base : Γ ⊢[PRAAx] unit (t+num 6) ≐ U*num 64 :=
      (pw_add two t (num 6)).eqTrans (congrMul (.eqRefl U) (show Γ ⊢[PRAAx] unit (num 6) ≐ num 64 from pw_numeral 2 6))
    have paid : Γ ⊢[PRAAx] le (num 3*U) (U*num 64) :=
      le_of_eq_add (d := num 61*U) (by ipra_ring)
    exact le_congr (.eqRefl _) (base.eqSymm.eqTrans (by ipra_ring)) paid
  have Q := distance_radius_mono _ _ _ _ one U (unit_positive (t+num 6)) hU hMeshSmall mesh
  have G := compact_observation t g w S D A E T k hw hE hT hPi hGamma
  have S₀ := literal_factor_sample s g w S D A hw hg
  have all := distance_triangle_same _ _ _ _ _ _ hU F
    (distance_triangle_same _ _ _ _ _ _ hU Q (distance_triangle_same _ _ _ _ _ _ hU G S₀))
  have precision : Γ ⊢[PRAAx] U ≐ unit s*num 8 :=
    (pw_add two s (num 3)).eqTrans (congrMul (.eqRefl (unit s)) (show Γ ⊢[PRAAx] unit (num 3) ≐ num 8 from pw_numeral 2 3))
  have budget : Γ ⊢[PRAAx] (two+(one+(num 4+one)))*unit s ≐ one*U :=
    (by ipra_ring : Γ ⊢[PRAAx] (two+(one+(num 4+one)))*unit s ≐ one*(unit s*num 8)).eqTrans
      (congrMul (.eqRefl one) precision.eqSymm)
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive s) (le_congr (.eqRefl _) budget (le_refl _)) all

#print axioms original_fine_gamma_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFineGammaFactor
