import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTailDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRealWeightAgreement
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianSquaredNormUpper

/-!
# One real factor of a sampled summand absorbed by the kernel of Newman's method

Notation: `W = weight K δ b t = rootWeight K δ b t / 2^K` is the exact floor of `t^(-δ/b)` at the
root clock `K` (`ComplexQuarticVariation.weight`); `S_J(x) = scalarSum x J`; the kernel is
`Q = kernelTable p l d (circleCutoff p l d T)`, with `R = circleRadius p l d` and
`ρ = realExponent p l d w`, twice the real part of its exponent at `w`.

## The real factor as a finite exponential

* `tailExponent v t δ b`: the rational sample `e` of the exponent `-(δ/b)·log t` that the named
  exponential `RawCharacterNamedRationalPower.weightSample v t δ b` evaluates: the sample at the
  precision `inputPrecision (exponentRadius t δ b) v` of the name
  `(-log t)·(δ/b)` (`RawCharacterNamedAnchorExponential.exponentF`), where `log t` is the
  harmonic-mesh logarithm of the integer `t`. `tailIndex v t δ b` is the cutoff of that
  evaluation.
* `weight_sample_finite`: `weightSample v t δ b = S_i(e)` with `i = tailIndex v t δ b`.
* `tail_exponent_bounded`: `|e| ≤ exponentRadius t δ b`.
* `weight_finite_exponential`: `|W - S_i(e)| ≤ 3/2^P` for `1 ≤ t`, `1 ≤ b`, `P ≤ v` and
  `rawClock P b ≤ K`. This is `t^(-δ/b) = exp(-(δ/b)·log t)` for the sampled objects, for every
  integer `t ≥ 1`: no bound on `t` is assumed.
* `weight_square_reading`: for `|e| ≤ R`, `T ≤ P`, and the cutoff `i` past `lastIndex R T`,

      |W·W̄ - S_J(e + ē)| ≤ (4 + 4·3^R + 1)/2^T,    J = rectangleCutoff R T.

  The squared absolute value of the real factor is the finite exponential of twice the real part
  of the sampled exponent, `e + ē = -2·(δ/b)·log t` up to the sampling.

## Absorption

* `tail_factor_absorbed`: for `w·w̄ = 1`, `1 ≤ t`, `1 ≤ b`, `1 ≤ d`, the clocks `T ≤ P ≤ v`,
  `rawClock P b ≤ K` and `lastIndex R T ≤ tailIndex v t δ b`: if `|e| ≤ R`, `|e + ē| ≤ R`,
  `|e + ē + ρ| ≤ R`, `e + ē + ρ` is a nonpositive real, and
  `kernelCap²·(4 + 4·3^R + 1) + (3^R + 1) + 1 ≤ 2^T`, then

      |W·Q(w)| ≤ 2.

  The hypothesis `e + ē + ρ ≤ 0` is the inequality
  `2·(δ/b)·log t ≥ (κ·s + (2·κ + λ))·s - 4` between the sampled exponent of the factor and the
  exponent of the kernel. It and the three bounds by `R` are hypotheses; they are not derived
  here.

The summand of the class sum beyond a cut is treated in `PrimeWindowTowerTailSummand`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailAbsorption

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weight weight_bound weightedPhase)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianExponentialRealPart (conjugate_product)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNamedPositiveExponentialOrder (scalar_coordinate_distance)
open GaussianRationalConjugation (point point_bound point_mul point_sub)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same norm_from_distance_same)
open GaussianRationalExponentialTail (lastIndex precisionDenominator scalar_cutoff_distance)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (evaluate positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq qsub)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalPowerAlgebra (commute_nested qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarExponentialProductTail (rectangleCutoff)
open GaussianPositiveRealArithmetic (positive)
open RationalValueBounds (upper upper_congr upper_mono upper_of_radius upper_triangle_same)
open RawCharacterNamedAnchorExponential (exponentData exponentF exponent_regular)
open RawCharacterNamedRationalPower (exponentRadius weightCoordinate weightSample)
open RawCharacterRealWeightAgreement (rawClock raw_weight_against_later)
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelCircle (circleCap circleCutoff circleRadius circle_radius_positive
  kernelNorm realExponent)
open PrimeWindowTowerKernelSquare (kernelCap kernel_bounded scalar_sum_square)
open PrimeWindowTowerTailDecay (kernel_against_decay)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The real factor as a finite exponential -/

/-- The rational sample of the exponent `-(δ/b)·log t` evaluated by `weightSample v t δ b`. -/
def tailExponent (v t δ b : PTm n) : PTm n :=
  GaussianRadiusExponentialName.query exponentF (exponentRadius t δ b) v
    (exponentData t (weightCoordinate δ b))

/-- The cutoff of the finite exponential sum evaluated by `weightSample v t δ b`. -/
def tailIndex (v t δ b : PTm n) : PTm n :=
  GaussianRadiusExponentialName.index (exponentRadius t δ b) v

/-- **The named real power is a finite exponential sum.** -/
theorem weight_sample_finite (v t δ b : PTm n) :
    Γ ⊢[PRAAx] weightSample v t δ b ≐ scalarSum (tailExponent v t δ b) (tailIndex v t δ b) :=
  GaussianRadiusExponentialName.sample_at exponentF (exponentRadius t δ b) v
    (exponentData t (weightCoordinate δ b))

/-- The sampled exponent is at most `exponentRadius t δ b` in absolute value. -/
theorem tail_exponent_bounded (v t δ b : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] bounded (tailExponent v t δ b) (exponentRadius t δ b) one :=
  GaussianRadiusExponentialName.query_bound exponentF (exponentRadius t δ b)
    (exponentData t (weightCoordinate δ b)) v
    (exponential_input _ _ (exponent_regular t (weightCoordinate δ b) ht))

/-- **The floor of `t^(-δ/b)` against the finite exponential of the sampled `-(δ/b)·log t`.** -/
theorem weight_finite_exponential (P v K t δ b : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hb : Γ ⊢[PRAAx] le one b) (hPv : Γ ⊢[PRAAx] le P v)
    (hK : Γ ⊢[PRAAx] le (rawClock P b) K) :
    Γ ⊢[PRAAx] distanceBounded (weight K δ b t)
      (scalarSum (tailExponent v t δ b) (tailIndex v t δ b)) (num 3) (unit P) :=
  distance_congr (.eqRefl _) (weight_sample_finite v t δ b) (.eqRefl _) (.eqRefl _)
    (raw_weight_against_later P v K t δ b ht hb hPv hK)

/-- The sampled real weight is at most one in absolute value. -/
theorem weight_unit (K δ b t : PTm n) : Γ ⊢[PRAAx] bounded (weight K δ b t) one one :=
  bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le K δ b t))
    (weight_bound K δ b t)

/-- The tail index of a radius is below the rectangle cutoff of that radius. -/
theorem last_index_rectangle (R T : PTm n) :
    Γ ⊢[PRAAx] le (lastIndex R T) (rectangleCutoff R T) := by
  have big : Γ ⊢[PRAAx] le (GaussianRationalExponentialTail.cutoff R T) (rectangleCutoff R T) := by
    unfold GaussianRationalExponentialTail.cutoff ExponentialTail.Nt rectangleCutoff
      GaussianScalarExponentialProductTail.reserve
      GaussianScalarExponentialProductTail.growthExponent
    ipra_le 15*𝔞 (R*(R+R))+30*𝔞 R+15*𝔞 T+636
  exact le_trans (le_succ_self _)
    (le_congr (GaussianRationalExponentialTail.last_successor R T).eqSymm (.eqRefl _) big)

private theorem shifted_denominator (T : PTm n) :
    Γ ⊢[PRAAx] le ((one+one)*pw two T) (one*precisionDenominator T) := by
  have step : Γ ⊢[PRAAx] le (succ T) (T+num 3) := by ipra_le 2
  have m : Γ ⊢[PRAAx] le (unit (succ T)) (unit (T+num 3)) :=
    GaussianExponentialReference.unit_monotone step
  have e : Γ ⊢[PRAAx] unit (succ T) ≐ (one+one)*pw two T :=
    (pw_succ two T).eqTrans (by ipra_ring)
  exact le_congr e (one_mul _).eqSymm m

/-- Two cutoffs past the tail index of the radius give finite exponential sums within `1/2^T`. -/
theorem scalar_sum_cutoffs (q R T i j : PTm n) (hq : Γ ⊢[PRAAx] bounded q R one)
    (hi : Γ ⊢[PRAAx] le (lastIndex R T) i) (hj : Γ ⊢[PRAAx] le (lastIndex R T) j) :
    Γ ⊢[PRAAx] distanceBounded (scalarSum q i) (scalarSum q j) one (pw two T) := by
  let base := lastIndex R T
  have hT : Γ ⊢[PRAAx] le one (pw two T) := pw_one_le Common.one_le_two T
  have hD : Γ ⊢[PRAAx] le one (precisionDenominator T) := pw_one_le Common.one_le_two _
  have at_ (k : PTm n) (hk : Γ ⊢[PRAAx] le base k) :
      Γ ⊢[PRAAx] distanceBounded (scalarSum q k) (scalarSum q base) one (precisionDenominator T) :=
    distance_congr
      (sum_index_congr scalarBody (congrSucc (eq_add_of_le hk).eqSymm) (.eqRefl _))
      (.eqRefl _) (.eqRefl _) (.eqRefl _) (scalar_cutoff_distance q R T (monus k base) hq)
  have both := distance_triangle_same _ _ _ _ _ _ hD (at_ i hi)
    (distance_symmetric _ _ _ _ hD (at_ j hj))
  exact distance_radius_mono _ _ _ _ _ _ hD hT (shifted_denominator T) both

/-- **The squared absolute value of the real factor is the finite exponential of twice the real
part of its sampled exponent.** -/
theorem weight_square_reading (R T P v K t δ b : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b) (hTP : Γ ⊢[PRAAx] le T P)
    (hPv : Γ ⊢[PRAAx] le P v) (hK : Γ ⊢[PRAAx] le (rawClock P b) K)
    (he : Γ ⊢[PRAAx] bounded (tailExponent v t δ b) R one)
    (hidx : Γ ⊢[PRAAx] le (lastIndex R T) (tailIndex v t δ b)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (weight K δ b t) (point (weight K δ b t)))
      (scalarSum (qadd (tailExponent v t δ b) (point (tailExponent v t δ b)))
        (rectangleCutoff R T))
      ((one*num 4+pw (num 3) R*num 4)+one) (pw two T) := by
  let W := weight K δ b t
  let e := tailExponent v t δ b
  let J := rectangleCutoff R T
  let σ := scalarSum e J
  have hT : Γ ⊢[PRAAx] le one (pw two T) := pw_one_le Common.one_le_two T
  have sample := weight_finite_exponential P v K t δ b ht hb hPv hK
  have coarse : Γ ⊢[PRAAx] distanceBounded W (scalarSum e (tailIndex v t δ b)) (num 3)
      (pw two T) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive P) hT
      (mul_le_mul_left (num 3) (GaussianExponentialReference.unit_monotone hTP)) sample
  have cut := scalar_sum_cutoffs e R T (tailIndex v t δ b) J he hidx (last_index_rectangle R T)
  have near : Γ ⊢[PRAAx] distanceBounded W σ (num 4) (pw two T) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hT coarse cut)
  have nearBar : Γ ⊢[PRAAx] distanceBounded (point W) (point σ) (num 4) (pw two T) :=
    bound_congr (point_sub W σ) (.eqRefl _) (.eqRefl _) (point_bound _ _ _ hT near)
  have bW := weight_unit (Γ := Γ) K δ b t
  have bσ : Γ ⊢[PRAAx] bounded (point σ) (pw (num 3) R) one :=
    point_bound _ _ one (le_refl one) (GaussianPositiveExponentialMajorant.disk_bound e R J he)
  have first := distance_mul_left_one hT bW nearBar
  have second : Γ ⊢[PRAAx] distanceBounded (qmul W (point σ)) (qmul σ (point σ))
      (pw (num 3) R*num 4) (pw two T) :=
    distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hT bσ near)
  have square := scalar_sum_square e R T hR he
  exact distance_triangle_same _ _ _ _ _ _ hT
    (distance_triangle_same _ _ _ _ _ _ hT first second) square

/-! ## Absorption -/

private theorem unit_scalar_represents : Γ ⊢[PRAAx]
    RationalArithmetic.represents (fstT (qone : PTm n)) (ZT.ofNat (one*one)) (one*one) := by
  have h := (GaussianRationalHorner.ofGaussian_represents (Γ := Γ)
    (ComplexLogarithmRemainder.oneCode : PTm n) one (le_refl one)).andE₁
  apply GaussianRationalHorner.scalar_congr (.eqRefl _) _ (one_mul one).eqSymm h
  apply ZT.derive
  simp only [ComplexLogarithmRemainder.oneCode, ComplexLogarithmRemainder.eval_re_code,
    ZT.toZ_ofNat]
  ipra_simps
  ring

/-- `(Q·Q̄)·(W·W̄) = (W·Q)·conj(W·Q)`. -/
private theorem norm_shuffle (W Q : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul Q (point Q)) (qmul W (point W)) ≐
      qmul (qmul W Q) (point (qmul W Q)) :=
  (qmul_commutative _ _).eqTrans
    ((qmul_associative W (point W) (qmul Q (point Q))).eqTrans
      ((qmul_congr (.eqRefl W) (commute_nested (point W) Q (point Q))).eqTrans
        ((qmul_associative W Q (qmul (point W) (point Q))).eqSymm.eqTrans
          (qmul_congr (.eqRefl _) (point_mul W Q).eqSymm))))

/-- The real part of `z·z̄` is the squared absolute value of `z`. -/
private theorem norm_real_part (z : PTm n) :
    Γ ⊢[PRAAx] fstT (qmul z (point z)) ≐ qnormSq z :=
  (congrFst (conjugate_product z)).eqTrans
    ((fst_pair _ _).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (GaussianRationalMetric.qnormSq_canonical z)))

section Circle

variable (p l d T w : PTm n)

/-- **One real factor absorbed by the kernel.** With `e = tailExponent v t δ b`,
`R = circleRadius p l d` and `ρ = realExponent p l d w`: if `|e| ≤ R`, `|e + ē| ≤ R`,
`|e + ē + ρ| ≤ R` and `e + ē + ρ` is a nonpositive real, then
`|weight K δ b t · Q(w)| ≤ 2`. -/
theorem tail_factor_absorbed (P v K t δ b : PTm n) (hd : Γ ⊢[PRAAx] le one d)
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
      (qmul (weight K δ b t) (evaluate (kernelTable p l d (circleCutoff p l d T)) w)) two one := by
  let W := weight K δ b t
  let Q := evaluate (kernelTable p l d (circleCutoff p l d T)) w
  let e := tailExponent v t δ b
  let x := qadd e (point e)
  let z := qmul W Q
  have hT : Γ ⊢[PRAAx] le one (pw two T) := pw_one_le Common.one_le_two T
  have reading := weight_square_reading (circleRadius p l d) T P v K t δ b
    (circle_radius_positive p l d hd) ht hb hTP hPv hK he hidx
  have bQ := kernel_bounded p l d (circleCutoff p l d T) w hd
    (PrimeWindowTowerKernelCircle.unit_bounded w unit)
  have bN : Γ ⊢[PRAAx] bounded (kernelNorm p l d T w) (kernelCap p l d*kernelCap p l d) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
      (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) bQ
        (point_bound _ _ one (le_refl one) bQ))
  have scaled := distance_mul_left_one hT bN reading
  have first := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hT scaled)
  have second := kernel_against_decay p l d T w x hd unit hx hz hneg
  have total := upper_triangle_same hT first second
  have value : Γ ⊢[PRAAx]
      fstT (qmul (kernelNorm p l d T w) (qmul W (point W))) ≐ qnormSq z :=
    (congrFst (norm_shuffle W Q)).eqTrans (norm_real_part z)
  have squared := upper_congr value (.eqRefl _) (.eqRefl _) (.eqRefl _) total
  have unitError : Γ ⊢[PRAAx] upper (qnormSq z) (fstT (qone : PTm n)) (one*one) (one*one) :=
    upper_mono _ _ _ _ _ _ hT squared (by ipra_le sl pay)
  exact bound_congr (.eqRefl _) (by ipra_ring) (one_mul one)
    (GaussianSquaredNormUpper.bound_of_represented_squared_upper z _ one one one one
      (le_refl one) (le_refl one) unit_scalar_represents unitError)

end Circle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailAbsorption
