import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTailAbsorption

/-!
# A finite exponential with a complex argument absorbed by the kernel of Newman's method

Notation: `S_i(h) = scalarSum h i`; the kernel is `Q = kernelTable p l d (circleCutoff p l d T)`,
with `R = circleRadius p l d`, and `ρ = realExponent p l d w` is twice the real part of its exponent
at a point `w` of the unit circle.

* `exponential_square_reading`: for `|h| ≤ R` and a cutoff `i ≥ lastIndex R T`,

      |S_i(h)·conj(S_i(h)) - S_J(h + h̄)| ≤ (2·3^R + 1)/2^T,    J = rectangleCutoff R T.

* `exponential_absorbed`: if moreover `|h + h̄| ≤ R`, `|h + h̄ + ρ| ≤ R`, the number `h + h̄ + ρ` is a
  nonpositive real and `kernelCap²·(4 + 4·3^R + 1) + (3^R + 1) + 1 ≤ 2^T`, then

      |S_i(h)·Q(w)| ≤ 2.

  No sign of `Re w` is assumed.

The complex argument `h` is that of one row of the head table, `-log t·(z - c)`; the corresponding
statement for the sampled real weights is `PrimeWindowTowerTailAbsorption.tail_factor_absorbed`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerLeftAbsorption

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianExponentialRealPart (conjugate_product)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open GaussianNamedPositiveExponentialOrder (scalar_coordinate_distance)
open GaussianRationalConjugation (point point_bound point_congr point_mul point_sub)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalExponentialTail (lastIndex)
open GaussianRationalHorner (canonical evaluate qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qnegative qnormSq)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalPowerAlgebra (commute_nested qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarExponentialProductTail (rectangleCutoff)
open GaussianPositiveRealArithmetic (positive)
open RationalValueBounds (upper upper_congr upper_mono upper_of_radius upper_triangle_same)
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelCircle (circleCap circleCutoff circleRadius circle_radius_positive
  kernelNorm realExponent)
open PrimeWindowTowerKernelSquare (kernelCap kernel_bounded scalar_sum_square)
open PrimeWindowTowerTailAbsorption (last_index_rectangle scalar_sum_cutoffs)
open PrimeWindowTowerTailDecay (kernel_against_decay)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The square of the absolute value -/

/-- **The squared absolute value of a finite exponential at a later cutoff.** -/
theorem exponential_square_reading (h R T i : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hh : Γ ⊢[PRAAx] bounded h R one) (hi : Γ ⊢[PRAAx] le (lastIndex R T) i) :
    Γ ⊢[PRAAx] distanceBounded (qmul (scalarSum h i) (point (scalarSum h i)))
      (scalarSum (qadd h (point h)) (rectangleCutoff R T))
      ((pw (num 3) R*one+pw (num 3) R*one)+one) (pw two T) := by
  let W := scalarSum h i
  let σ := scalarSum h (rectangleCutoff R T)
  have hT : Γ ⊢[PRAAx] le one (pw two T) := pw_one_le Common.one_le_two T
  have near : Γ ⊢[PRAAx] distanceBounded W σ one (pw two T) :=
    scalar_sum_cutoffs h R T i (rectangleCutoff R T) hh hi (last_index_rectangle R T)
  have nearBar : Γ ⊢[PRAAx] distanceBounded (point W) (point σ) one (pw two T) :=
    bound_congr (point_sub W σ) (.eqRefl _) (.eqRefl _) (point_bound _ _ _ hT near)
  have bW : Γ ⊢[PRAAx] bounded W (pw (num 3) R) one :=
    GaussianPositiveExponentialMajorant.disk_bound h R i hh
  have bσ : Γ ⊢[PRAAx] bounded (point σ) (pw (num 3) R) one :=
    point_bound _ _ one (le_refl one)
      (GaussianPositiveExponentialMajorant.disk_bound h R (rectangleCutoff R T) hh)
  have first := distance_mul_left_one hT bW nearBar
  have second : Γ ⊢[PRAAx] distanceBounded (qmul W (point σ)) (qmul σ (point σ))
      (pw (num 3) R*one) (pw two T) :=
    distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hT bσ near)
  exact distance_triangle_same _ _ _ _ _ _ hT
    (distance_triangle_same _ _ _ _ _ _ hT first second) (scalar_sum_square h R T hR hh)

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

/-- **A finite exponential absorbed by the kernel.** With `R = circleRadius p l d` and
`ρ = realExponent p l d w`: if `|h| ≤ R`, `|h + h̄| ≤ R`, `|h + h̄ + ρ| ≤ R` and `h + h̄ + ρ` is a
nonpositive real, then `|S_i(h)·Q(w)| ≤ 2` for every cutoff `i ≥ lastIndex R T`. -/
theorem exponential_absorbed (h i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone)
    (hh : Γ ⊢[PRAAx] bounded h (circleRadius p l d) one)
    (hi : Γ ⊢[PRAAx] le (lastIndex (circleRadius p l d) T) i)
    (hx : Γ ⊢[PRAAx] bounded (qadd h (point h)) (circleRadius p l d) one)
    (hz : Γ ⊢[PRAAx]
      bounded (qadd (qadd h (point h)) (realExponent p l d w)) (circleRadius p l d) one)
    (hneg : Γ ⊢[PRAAx]
      positive (qnegative (qadd (qadd h (point h)) (realExponent p l d w))))
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T)) :
    Γ ⊢[PRAAx] bounded
      (qmul (scalarSum h i) (evaluate (kernelTable p l d (circleCutoff p l d T)) w)) two one := by
  let W := scalarSum h i
  let Q := evaluate (kernelTable p l d (circleCutoff p l d T)) w
  let x := qadd h (point h)
  let z := qmul W Q
  have hT : Γ ⊢[PRAAx] le one (pw two T) := pw_one_le Common.one_le_two T
  have reading := exponential_square_reading h (circleRadius p l d) T i
    (circle_radius_positive p l d hd) hh hi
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
  have unitError : Γ ⊢[PRAAx] upper (qnormSq z) (fstT (qone : PTm n)) (one*one) (one*one) := by
    refine upper_mono _ _ _ _ _ _ hT squared ?_
    ipra_le sl pay+(𝔞 (kernelCap p l d)*𝔞 (kernelCap p l d))*
      (4+2*𝔞 (pw (num 3) (circleRadius p l d)))
  exact bound_congr (.eqRefl _) (by ipra_ring) (one_mul one)
    (GaussianSquaredNormUpper.bound_of_represented_squared_upper z _ one one one one
      (le_refl one) (le_refl one) unit_scalar_represents unitError)

end Circle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerLeftAbsorption
