import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentGrid
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.Tails.GaussianGammaCanonicalTailExponential

/-! At zero frequency every phase observation is exactly one, so each
half of the Fourier mass is the original common-grid Gaussian moment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierZeroFrequency

open_ipra
open ComplexLogarithmRemainder (eval_im_code eval_re_code zeroCode)
open GaussianCompactRiemannName (grid)
open GaussianEulerIntegrandName (decayData decayF)
open GaussianFourierGridTelescope (gridBody gridData grid_at nodeValue subst_gridData)
open GaussianFourierMomentCommonGrid (commonData common_moment_at commonQuadrature nodes weights weight)
open GaussianFourierMomentFubini (moment momentBody)
open GaussianFourierMomentGrid (zeroMoment)
open GaussianFourierPhaseIncrement (phase)
open GaussianFourierPhasePoint (native point)
open GaussianFourierProductCell (observation)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRadiusExponentialName (index inputPrecision query sample_at sample_canonical subst_sample value)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_index_congr)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical ofGaussian_represents positive_product qzero
  represents_congr zero_represents)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalReciprocal (power power_zero)
open GaussianRationalRiemannRefinement (leftSum)
open GaussianRationalSyntheticDivision (qmul_congr qone qzero_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRootAlgebra (equal_of_values im_neg im_zero re_neg re_zero)
open GaussianSineProductImaginaryLogDerivative (axisNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem point_zero (negative : Bool) (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] point negative zero B ≐ qzero := by
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (native negative zero) zeroCode := by
    cases negative <;> apply equal_of_values <;>
      simp [native, axisNumerator, re_zero, im_zero, re_neg, im_neg, eval_re_code, eval_im_code, ZT.toZ_ofNat]
  exact canonical_unique _ _ _ B (ofGaussian_canonical _ _ hB) qzero_canonical hB
    (represents_congr (.eqRefl _) e (.eqRefl _) (ofGaussian_represents _ _ hB)) (zero_represents B)

theorem phase_zero (negative : Bool) (p R B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] phase negative p R zero B ≐ qone := by
  have pointRead : Γ ⊢[PRAAx] query constantF R p (point negative zero B) ≐ qzero :=
    (constant_at (inputPrecision R p) (point negative zero B)).eqTrans (point_zero negative B hB)
  have finite : Γ ⊢[PRAAx] value constantF R p (point negative zero B) ≐ scalarSum qzero (index R p) :=
    sum_index_congr scalarBody (.eqRefl _) pointRead
  exact (sample_at constantF R p _).eqTrans (finite.eqTrans (scalar_zero_point _))

private theorem observation_zero (negative : Bool) (p R b A B c d : PTm n)
    (hB : Γ ⊢[PRAAx] le one (b*B)) :
    Γ ⊢[PRAAx] observation negative p R zero b A B c d ≐ weight p A B c d := by
  have hp : Γ ⊢[PRAAx] phase negative p R (zero*A) (b*B) ≐ phase negative p R zero (b*B) := by
    ipra_congr (phase negative (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl p, .eqRefl R, zero_mul A, .eqRefl (b*B)]
      using [phase, subst_sample, GaussianFourierPhasePoint.subst_point]
  have hw : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (weight p A B c d) := by
    let u := c*(A*A)
    let v := d*(B*B)
    change Γ ⊢[PRAAx] GaussianRationalHorner.canonical (ap2 decayF p (decayData u v))
    exact sample_canonical constantF (GaussianNameBounds.U constantF (GaussianEulerIntegrandName.decayPoint u v)) p (GaussianEulerIntegrandName.decayPoint u v)
  exact (qmul_congr (.eqRefl _) (hp.eqTrans (phase_zero negative p R (b*B) hB))).eqTrans (qmul_one_right _ hw)

private theorem row_at (negative : Bool) (i p R b a C E N c d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] inst2 (gridBody false negative) i (gridData p R zero b a C E N c d) ≐
      inst2 (momentBody nodes weights) i (pairT zero (commonData p N a C E c d)) := by
  let t := grid i N a C E
  have left := (grid_at false negative i p R zero b a C E N c d).eqTrans
    (observation_zero negative p R b (a*N+C*i) (E*N) c d (positive_product _ _ hb (positive_product _ _ hE hN)))
  have read := common_moment_at (Γ := Γ) p i zero N a C E c d
  have exponent : Γ ⊢[PRAAx] power (fraction (fstT t) (sndT t)) (two*zero) ≐
      qone := by
    have eq : Γ ⊢[PRAAx] power (fraction (fstT t) (sndT t)) (two*zero) ≐
        power (fraction (fstT t) (sndT t)) zero := by
      ipra_congr (power (var 0) (var 1) : PTm 2) with [.eqRefl _, mul_zero two]
    exact eq.eqTrans (power_zero _)
  let u := GaussianEulerIntegrandName.decayPoint (c*(fstT t*fstT t)) (d*(sndT t*sndT t))
  have hw : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (weight p (fstT t) (sndT t) c d) :=
    sample_canonical constantF (GaussianNameBounds.U constantF u) p u
  have weightRead : Γ ⊢[PRAAx] weight p (fstT t) (sndT t) c d ≐ weight p (a*N+C*i) (E*N) c d := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, fst_pair _ _, snd_pair _ _, .eqRefl c, .eqRefl d] using [t, grid]
  exact left.eqTrans ((read.eqTrans ((qmul_congr (.eqRefl _) exponent).eqTrans
    ((qmul_one_right _ hw).eqTrans weightRead))).eqSymm)

/-- Every positive or reflected zero-frequency quadrature is exactly
the common degree-zero Gaussian quadrature, at any runtime clock. -/
theorem zero_frequency_half (negative : Bool) (p R b a C E N c d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] zeroMoment negative p R zero b a C E N c d ≐ commonQuadrature p zero N a C E c d := by
  unfold zeroMoment leftSum commonQuadrature moment
  apply qmul_congr (.eqRefl _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] with [hb, hE, hN] using [subst_gridData, GaussianFourierMomentCommonGrid.subst_commonData]
  let sh (u : PTm n) := Syn.shift u
  exact row_at negative (var 0) (sh p) (sh R) (sh b) (sh a) (sh C) (sh E) (sh N) (sh c) (sh d) hb hE hN

#print axioms phase_zero
#print axioms zero_frequency_half

end LeanProofs.IPRA.Analysis.GaussianFourierZeroFrequency
