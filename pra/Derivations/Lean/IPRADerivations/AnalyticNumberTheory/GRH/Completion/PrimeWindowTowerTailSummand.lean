import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTailAbsorption
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTailModulus

/-!
# A sampled summand beyond a cut times the kernel of Newman's method

Notation of `PrimeWindowTowerTailAbsorption`: `W = weight K δ b t₀` is the exact floor of
`t₀^(-δ/b)` at the root clock `K`, `e = tailExponent v t₀ δ b` is the sampled exponent
`-(δ/b)·log t₀`, the kernel is `Q = kernelTable p l d (circleCutoff p l d T)`,
`R = circleRadius p l d`, and `ρ = realExponent p l d w`.

* `ceilWeight K δ b t = (rootWeight K δ b t + 1)/2^K`, the floor of `t^(-δ/b)` plus one unit of
  the root clock; `ceil_weight_near`: `|ceilWeight - weight| ≤ 1/2^K`.
* `bounded_scale_transfer`: for `m ≥ 1`, from `|z| ≤ c·m/D` and `|(m/D')·Q| ≤ A/B` it follows
  that `|z·Q| ≤ c·A·D'/(D·B)`. The factor `m/D'` is moved from the bound of `z` onto `Q`.
* `ceil_weight_absorbed`: under the hypotheses of
  `PrimeWindowTowerTailAbsorption.tail_factor_absorbed` at `t₀`,

      |ceilWeight K δ b t₀ · Q(w)| ≤ (kernelCap + 2·2^K)/2^K.

* `summand_beyond_absorbed`: for `1 ≤ t₀ ≤ t`, under the same hypotheses at `t₀`,

      |weightedPhase K P' (a₀ + δ) b u v' den t · Q(w)|
          ≤ 3·(rootWeight K a₀ b t + 1)·(kernelCap + 2·2^K) / 4^K.

  The sampled value of `t^(-s)` at `Re s = (a₀ + δ)/b`, times the kernel, is at most
  `3·(2 + kernelCap/2^K)` times the real weight `(rootWeight K a₀ b t + 1)/2^K` of the anchor
  `a₀/b` at the same integer `t`. The hypotheses concern the cut `t₀` only; they are the bounds
  `|e| ≤ R`, `|e + ē| ≤ R`, `|e + ē + ρ| ≤ R`, the inequality `e + ē + ρ ≤ 0` between the
  sampled exponent at `t₀` and the exponent of the kernel, the clocks, and one payment at `2^T`.
  None of them is derived here.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailSummand

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (mul normSq oneCode scale)
open ComplexQuarticVariation (weight weightedPhase)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (norm_from_distance_same)
open GaussianRationalHorner (evaluate ofGaussian ofGaussian_represents positive_product qadd qmul
  qmul_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_of_cleared bounded_to_cleared distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalExponentialTail (lastIndex)
open GaussianPositiveRealArithmetic (positive)
open GaussianRootAlgebra (equal equal_of_values im_one im_scale im_sub re_one re_scale re_sub sub)
open RawCharacterRealWeightAgreement (rawClock)
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelCircle (circleCap circleCutoff circleRadius realExponent)
open PrimeWindowTowerKernelSquare (kernelCap kernel_bounded)
open PrimeWindowTowerTailAbsorption (tailExponent tailIndex tail_factor_absorbed)
open PrimeWindowTowerTailModulus (weighted_phase_above)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The floor of `t^(-δ/b)` at the root clock `K` plus one unit of that clock. -/
def ceilWeight (K δ b t : PTm n) : PTm n :=
  ofGaussian (scale (succ (rootWeight K δ b t)) oneCode) (unit K)

private theorem scale_one_norm (m : PTm n) : Γ ⊢[PRAAx] normSq (scale m oneCode) ≐ m*m :=
  (ComplexLogarithmRemainder.normSq_scale _ _).eqTrans
    ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_one).eqTrans
      (Common.mul_one_right _))

/-- **The ceiling weight is within one unit of the root clock of the floor.** -/
theorem ceil_weight_near (K δ b t : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (ceilWeight K δ b t) (weight K δ b t) one (unit K) := by
  let y := rootWeight K δ b t
  let D := unit K
  have hD := unit_positive (Γ := Γ) K
  have diff : Γ ⊢[PRAAx] equal (sub (scale (succ y) oneCode) (scale y oneCode)) oneCode := by
    apply equal_of_values <;> simp only [re_sub, im_sub, re_scale, im_scale, re_one, im_one]
    all_goals
      ipra_simps
      ring
  have sq := (GaussianRootAlgebra.normSq_equal diff).eqTrans
    (ComplexLogarithmRemainder.normSq_one (Γ := Γ))
  apply (GaussianRationalMetric.bounded_difference_iff _ _ _ _ D one D hD hD
    (ofGaussian_represents _ _ hD) (ofGaussian_represents _ _ hD)).iffMpr
  exact le_congr (congrMul (.eqRefl _) sq).eqSymm (by ipra_ring) (le_refl ((D*D)*one))

/-- **A positive integer factor moved from a bound onto the second factor.** For `m ≥ 1`: from
`|z| ≤ c·m/D` and `|(m/D')·Q| ≤ A/B` it follows that `|z·Q| ≤ c·A·D'/(D·B)`. -/
theorem bounded_scale_transfer (z Q c m D D' A B : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D') (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z (c*m) D)
    (hQ : Γ ⊢[PRAAx] bounded (qmul (ofGaussian (scale m oneCode) D') Q) A B) :
    Γ ⊢[PRAAx] bounded (qmul z Q) (c*A*D') (D*B) := by
  let g := rawGaussian z
  let G := rawDen z
  let q := rawGaussian Q
  let E := rawDen Q
  have hG := raw_den_positive (Γ := Γ) z
  have hE := raw_den_positive (Γ := Γ) Q
  have rz := raw_represents (Γ := Γ) z
  have rQ := raw_represents (Γ := Γ) Q
  have hmm := Common.pos_of_one_le (positive_product m m hm hm)
  have first := bounded_to_cleared z g G (c*m) D hG hD rz hz
  have rV := qmul_represents _ _ _ _ _ _ hD' hE (ofGaussian_represents (scale m oneCode) D' hD') rQ
  have second := bounded_to_cleared _ _ (D'*E) A B (positive_product _ _ hD' hE) hB rV hQ
  have normV : Γ ⊢[PRAAx] normSq (mul (scale m oneCode) q) ≐ (m*m)*normSq q :=
    (ComplexLogarithmRemainder.normSq_mul _ _).eqTrans (congrMul (scale_one_norm m) (.eqRefl _))
  have second' := le_congr (congrMul (.eqRefl (B*B)) normV) (.eqRefl _) second
  have prod := Common.mul_le_mul first second'
  have target : Γ ⊢[PRAAx] le (((D*B)*(D*B))*(normSq g*normSq q))
      (((c*A*D')*(c*A*D'))*((G*E)*(G*E))) := by
    apply mul_le_cancel_at hmm
    ipra_le sl prod
  exact bounded_of_cleared _ _ (G*E) (c*A*D') (D*B) (positive_product _ _ hG hE)
    (positive_product _ _ hD hB) (qmul_represents _ _ _ _ _ _ hG hE rz rQ)
    (le_congr (congrMul (.eqRefl _) (ComplexLogarithmRemainder.normSq_mul g q)).eqSymm
      (.eqRefl _) target)

section Circle

variable (p l d T w : PTm n)

/-- **The ceiling weight at the cut absorbed by the kernel.** Under the hypotheses of
`tail_factor_absorbed`: `|ceilWeight K δ b t · Q(w)| ≤ (kernelCap + 2·2^K)/2^K`. -/
theorem ceil_weight_absorbed (P v K t δ b : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b) (hTP : Γ ⊢[PRAAx] le T P)
    (hPv : Γ ⊢[PRAAx] le P v) (hK : Γ ⊢[PRAAx] le (rawClock P b) K)
    (he : Γ ⊢[PRAAx] bounded (tailExponent v t δ b) (circleRadius p l d) one)
    (hidx : Γ ⊢[PRAAx] le (lastIndex (circleRadius p l d) T) (tailIndex v t δ b))
    (hx : Γ ⊢[PRAAx]
      bounded (qadd (tailExponent v t δ b) (point (tailExponent v t δ b))) (circleRadius p l d)
        one)
    (hz : Γ ⊢[PRAAx]
      bounded
        (qadd (qadd (tailExponent v t δ b) (point (tailExponent v t δ b)))
          (realExponent p l d w)) (circleRadius p l d) one)
    (hneg : Γ ⊢[PRAAx]
      positive
        (GaussianRationalMetric.qnegative
          (qadd (qadd (tailExponent v t δ b) (point (tailExponent v t δ b)))
            (realExponent p l d w))))
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T)) :
    Γ ⊢[PRAAx] bounded
      (qmul (ceilWeight K δ b t) (evaluate (kernelTable p l d (circleCutoff p l d T)) w))
      (kernelCap p l d*one+two*GaussianCoefficientNameBounds.unit K)
      (GaussianCoefficientNameBounds.unit K) := by
  let Q := evaluate (kernelTable p l d (circleCutoff p l d T)) w
  have hD := unit_positive (Γ := Γ) K
  have bQ := kernel_bounded p l d (circleCutoff p l d T) w hd
    (PrimeWindowTowerKernelCircle.unit_bounded w unit)
  have floor := tail_factor_absorbed p l d T w P v K t δ b hd unit ht hb hTP hPv hK he hidx hx hz
    hneg pay
  have base : Γ ⊢[PRAAx] bounded (qmul Q (weight K δ b t))
      (two*GaussianCoefficientNameBounds.unit K) (GaussianCoefficientNameBounds.unit K) :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) hD
      (le_of_eq_add (d := zero) (by ipra_ring))
      (bound_congr (qmul_commutative _ _) (.eqRefl _) (.eqRefl _) floor)
  have near := distance_mul_left_one hD bQ (ceil_weight_near K δ b t)
  exact bound_congr (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (norm_from_distance_same hD near base)

/-- **A sampled summand beyond the cut times the kernel.** For `1 ≤ t₀ ≤ t`, under the hypotheses
of `tail_factor_absorbed` at `t₀`:
`|weightedPhase K P' (a₀ + δ) b u v' den t · Q(w)| ≤
3·(rootWeight K a₀ b t + 1)·(kernelCap + 2·2^K)/4^K`. -/
theorem summand_beyond_absorbed (P v K t₀ δ b a₀ P' u v' den t : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone)
    (ht₀ : Γ ⊢[PRAAx] le one t₀) (ht : Γ ⊢[PRAAx] le t₀ t) (hb : Γ ⊢[PRAAx] le one b)
    (hden : Γ ⊢[PRAAx] le one den) (hTP : Γ ⊢[PRAAx] le T P)
    (hPv : Γ ⊢[PRAAx] le P v) (hK : Γ ⊢[PRAAx] le (rawClock P b) K)
    (he : Γ ⊢[PRAAx] bounded (tailExponent v t₀ δ b) (circleRadius p l d) one)
    (hidx : Γ ⊢[PRAAx] le (lastIndex (circleRadius p l d) T) (tailIndex v t₀ δ b))
    (hx : Γ ⊢[PRAAx]
      bounded (qadd (tailExponent v t₀ δ b) (point (tailExponent v t₀ δ b)))
        (circleRadius p l d) one)
    (hz : Γ ⊢[PRAAx]
      bounded
        (qadd (qadd (tailExponent v t₀ δ b) (point (tailExponent v t₀ δ b)))
          (realExponent p l d w)) (circleRadius p l d) one)
    (hneg : Γ ⊢[PRAAx]
      positive
        (GaussianRationalMetric.qnegative
          (qadd (qadd (tailExponent v t₀ δ b) (point (tailExponent v t₀ δ b)))
            (realExponent p l d w))))
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T)) :
    Γ ⊢[PRAAx] bounded
      (qmul (weightedPhase K P' (a₀+δ) b u v' den t)
        (evaluate (kernelTable p l d (circleCutoff p l d T)) w))
      ((num 3*succ (rootWeight K a₀ b t))*
          (kernelCap p l d*one+two*GaussianCoefficientNameBounds.unit K)*
        GaussianCoefficientNameBounds.unit K)
      ((GaussianCoefficientNameBounds.unit K*GaussianCoefficientNameBounds.unit K)*
        GaussianCoefficientNameBounds.unit K) := by
  have hD := unit_positive (Γ := Γ) K
  have modulus := weighted_phase_above K P' a₀ δ b u v' den t t₀ hb ht₀ ht hden
  have ceil := ceil_weight_absorbed p l d T w P v K t₀ δ b hd unit ht₀ hb hTP hPv hK he hidx hx hz
    hneg pay
  exact bounded_scale_transfer _ _ (num 3*succ (rootWeight K a₀ b t))
    (succ (rootWeight K δ b t₀)) _ _ _ _ (Common.one_le_succ _) (positive_product _ _ hD hD) hD hD
    (bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) modulus) ceil

end Circle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailSummand
