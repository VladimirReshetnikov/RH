import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalWeightRatioError
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicIntegerExponential
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Constant-radius Taylor comparison and sharper cubic-ratio error for the
exponentiated harmonic-logarithm ratio `(exp (s * log ((k+1)/k)) - (1 + s/k))`.
All intermediate exponential comparisons use a fixed numerical disk `88`
(independent of `s` and the ordinate), establishing `sharp_ratio_error` with
step error `(3k+1)/(6 k^3) + O(1 / 2^p)`. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open ComplexLogarithmRemainder (oneCode)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianDominantPairAlgebra
  (radiusNumerator radiusPoint subst_radiusPoint radius_congr radius_represents radius_bounded
   radius_multiply radius_one radius_power)
open GaussianExponentialRadiusIndependence (independent_radii_proper)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianHarmonicIntegerExponential
  (scaledExpF scaledData scaledQuery scaledCutoff rationalPower scaled_sample_finite
   scaled_integer_power subst_rationalPower subst_scaledData)
open GaussianHarmonicLogarithmName
  (nameF data sample sample_at name_regular compact_sample_bound cross_original sample_real
   subst_data subst_clock subst_sample)
open GaussianNameArithmetic (multiplyF multiplyData multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_at diagonal_refl cross_to_diagonal)
open GaussianPolynomialPerturbation (power_positive)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRadiusExponentialName
  (index inputPrecision input boundedSamples bounded_samples_at index_positive precision_budget
   subst_index subst_inputPrecision)
open GaussianRationalDistanceOrder
  (distance_congr distance_symmetric distance_radius_mono distance_radius_mono_den
   distance_radius_mono_same distance_radius_scale distance_two_errors_same
   distance_at_earlier_precisions distance_triangle_same norm_from_distance_same)
open GaussianRationalExponentialTail
  (lastIndex cutoff precisionDenominator precision_positive last_successor scalar_cutoff_distance)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner
  (canonical ofGaussian qzero qadd qmul positive_product qmul_canonical qadd_canonical
   ofGaussian_canonical canonical_unique represents represents_congr zero_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric
  (bounded distanceBounded qnegative qsub qsub_canonical qsub_represents bounded_to_cleared
   subst_bounded)
open GaussianRationalNaturalScale
  (naturalPoint natScale natScale_as_product natScale_one_canonical natScale_congr
   natScale_canonical)
open GaussianRationalPolynomialExponential
  (inverseFactorial subst_inverseFactorial factorial_positive inverse_factorial_represents
   inverse_factorial_canonical scalarBody scalarSum subst_scalarSum scalar_sum_zero scalar_sum_succ)
open GaussianRationalPowerAlgebra (qmul_commutative power_product)
open GaussianRationalRadiusExponentialLipschitz (factor scalar_sum_lipschitz)
open GaussianRationalReciprocal
  (power powerF power_zero power_succ power_canonical bounded_power bounded_product
   bounded_product_one bounded_product_one_left bounded_product_one_right bounded_sum bound_congr)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qadd_congr qmul_congr qsub_congr)
open PrincipalWeightRatioName
  (ratioExponentF ratioExponentData ratioF ratioData ratio_exponent_regular)
open PrincipalZetaBoundaryCell (firstOrderRatio)
open RationalHarmonicInterval (interval horizon common common_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Geometric sums and factored exponential difference -/

/-- Partial geometric sum `∑_{j=0}^{m-1} s^j`. -/
def geoSum (s m : PTm n) : PTm n :=
  sum (power (var 1) (var 0)) m s

ipra_subst geoSum [GaussianRationalReciprocal.subst_power]

theorem geoSum_canonical (s m : PTm n) : Γ ⊢[PRAAx] canonical (geoSum s m) :=
  GaussianRationalFiniteSum.sum_canonical _ _ _

theorem geoSum_zero (s : PTm n) : Γ ⊢[PRAAx] geoSum s zero ≐ qzero :=
  GaussianRationalFiniteSum.sum_zero _ s

theorem geoSum_succ (s m : PTm n) : Γ ⊢[PRAAx] geoSum s (succ m) ≐ qadd (geoSum s m) (power s m) := by
  have heq : inst2 (power (var 1) (var 0)) m s = power s m := by
    simp [inst2, GaussianRationalReciprocal.subst_power]
  simpa only [geoSum, heq] using GaussianRationalFiniteSum.sum_succ (Γ := Γ) (power (var 1) (var 0)) m s

private def geo3Step : PTm 3 := var 1 + pw (num 3) (var 0)
private def geo3F : PR 2 := rec2 (zero : PTm 1) geo3Step

/-- Majorant `∑_{j=0}^{m-1} 3^j`. -/
def geo3 (m : PTm n) : PTm n := ap2 geo3F m zero

ipra_subst geo3

theorem geo3_zero : Γ ⊢[PRAAx] geo3 zero ≐ zero := by
  simpa [geo3, geo3F] using rec2_zero (Γ := Γ) zero geo3Step zero

theorem geo3_succ (m : PTm n) : Γ ⊢[PRAAx] geo3 (succ m) ≐ geo3 m + pw (num 3) m := by
  simpa [geo3, geo3F, geo3Step] using rec2_succ (Γ := Γ) zero geo3Step m zero

theorem geoSum_mul_sub (s m : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub s qone) (geoSum s m) ≐ qsub (power s m) qone := by
  have all : Γ ⊢[PRAAx] .all (qmul (qsub (Syn.shift s) qone) (geoSum (Syn.shift s) (var 0)) ≐
      qsub (power (Syn.shift s) (var 0)) qone) := by
    ipra_qfind [subst_geoSum, GaussianRationalHorner.subst_qmul, GaussianRationalMetric.subst_qsub,
        GaussianRationalSyntheticDivision.subst_qone, GaussianRationalReciprocal.subst_power]
    · have h0 := geoSum_zero (Γ := Γ) s
      have p0 := power_zero (Γ := Γ) s
      ipra_gauss_eq with [h0, p0]
    · let s' := Syn.shift s
      let Δ := (qmul (qsub s' qone) (geoSum s' (var 0)) ≐ qsub (power s' (var 0)) qone) :: Γ.map Fm.shift
      have hc1 := geoSum_canonical (Γ := Δ) s' (var 0)
      have hc2 := power_canonical (Γ := Δ) s' (var 0)
      have hs1 := geoSum_succ (Γ := Δ) s' (var 0)
      have hp1 := power_succ (Γ := Δ) s' (var 0)
      have hdist : Δ ⊢[PRAAx] qmul (qsub s' qone) (qadd (geoSum s' (var 0)) (power s' (var 0))) ≐
          qadd (qmul (qsub s' qone) (geoSum s' (var 0))) (qmul (qsub s' qone) (power s' (var 0))) := by
        ipra_gauss_eq with [hc1, hc2]
      have hfinish : Δ ⊢[PRAAx] qadd (qsub (power s' (var 0)) qone) (qmul (qsub s' qone) (power s' (var 0))) ≐
          qsub (qmul (power s' (var 0)) s') qone := by
        ipra_gauss_eq with [hc2]
      have hmain := hdist.eqTrans ((qadd_congr Prf.hyp0 (.eqRefl _)).eqTrans hfinish)
      exact (qmul_congr (.eqRefl _) hs1).eqTrans (hmain.eqTrans (qsub_congr hp1.eqSymm (.eqRefl qone)))
  simpa [subst_geoSum, GaussianRationalHorner.subst_qmul, GaussianRationalMetric.subst_qsub,
    GaussianRationalSyntheticDivision.subst_qone, GaussianRationalReciprocal.subst_power] using all.allE m

theorem geoSum_bound (s m : PTm n) (hs : Γ ⊢[PRAAx] bounded s (num 3) one) :
    Γ ⊢[PRAAx] bounded (geoSum s m) (geo3 m) one := by
  have hsSh : Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift s) (num 3) one := by
    simpa [Fm.shift, Syn.shift, subst_bounded] using hs.shift
  have all : Γ ⊢[PRAAx] .all (bounded (geoSum (Syn.shift s) (var 0)) (geo3 (var 0)) one) := by
    ipra_qfind (le_QF _ _) [subst_bounded, subst_geoSum, subst_geo3]
    · exact bound_congr (geoSum_zero s).eqSymm (geo3_zero (Γ := Γ)).eqSymm (.eqRefl one)
        (GaussianMonicResidualRadius.zero_bounded zero one (le_refl one))
    · let s' := Syn.shift s
      let Δ := bounded (geoSum s' (var 0)) (geo3 (var 0)) one :: Γ.map Fm.shift
      have hp : Δ ⊢[PRAAx] bounded (power s' (var 0)) (pw (num 3) (var 0)) one :=
        bound_congr (.eqRefl _) (.eqRefl _) (pw_base_one (Γ := Δ) (var 0))
          (bounded_power (Γ := Δ) s' (num 3) one (var 0) (le_refl one) hsSh.wk)
      have hadd := bounded_sum (Γ := Δ) _ _ _ one _ one (le_refl one) (le_refl one) Prf.hyp0 hp
      have hrad : Δ ⊢[PRAAx] geo3 (var 0) * one + pw (num 3) (var 0) * one ≐ geo3 (succ (var 0)) :=
        (by ipra_ring : Δ ⊢[PRAAx] geo3 (var 0) * one + pw (num 3) (var 0) * one ≐
          geo3 (var 0) + pw (num 3) (var 0)).eqTrans (geo3_succ (Γ := Δ) _).eqSymm
      exact bound_congr (geoSum_succ (Γ := Δ) _ _).eqSymm hrad (one_mul one) hadd
  simpa [subst_bounded, subst_geoSum, subst_geo3] using all.allE m

/-- Summand of `diffSum s u M`: `((var 0 + 1)!)⁻¹ * geoSum s (var 0) * u^(var 0 + 1)`. -/
def diffBody : PTm 2 :=
  qmul (inverseFactorial (succ (var 0)))
    (qmul (geoSum (fstT (var 1)) (var 0)) (power (sndT (var 1)) (succ (var 0))))

/-- Factored difference `(scalarSum (s*u) M - (1 + s*(scalarSum u M - 1))) / (s*(s-1))`. -/
def diffSum (s u M : PTm n) : PTm n := sum diffBody M (pairT s u)

ipra_subst diffSum

theorem diffSum_canonical (s u M : PTm n) : Γ ⊢[PRAAx] canonical (diffSum s u M) :=
  GaussianRationalFiniteSum.sum_canonical _ _ _

theorem diffSum_zero (s u : PTm n) : Γ ⊢[PRAAx] diffSum s u zero ≐ qzero :=
  GaussianRationalFiniteSum.sum_zero _ _

theorem diffBody_at (s u m : PTm n) : Γ ⊢[PRAAx]
    inst2 diffBody m (pairT s u) ≐
      qmul (inverseFactorial (succ m)) (qmul (geoSum s m) (power u (succ m))) := by
  have hg : Γ ⊢[PRAAx] geoSum (fstT (pairT s u)) m ≐ geoSum s m :=
    sum_index_congr (power (var 1) (var 0)) (.eqRefl m) (fst_pair s u)
  have hp : Γ ⊢[PRAAx] power (sndT (pairT s u)) (succ m) ≐ power u (succ m) :=
    congrAp2 powerF (.eqRefl (succ m)) (snd_pair s u)
  have hSimp : inst2 diffBody m (pairT s u) =
      qmul (inverseFactorial (succ m)) (qmul (geoSum (fstT (pairT s u)) m) (power (sndT (pairT s u)) (succ m))) := by
    simp only [diffBody, inst2, subst_inverseFactorial, subst_geoSum, GaussianRationalReciprocal.subst_power,
      GaussianRationalHorner.subst_qmul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ]
  rw [hSimp]
  exact qmul_congr (.eqRefl _) (qmul_congr hg hp)

theorem diffSum_succ (s u m : PTm n) : Γ ⊢[PRAAx]
    diffSum s u (succ m) ≐
      qadd (diffSum s u m) (qmul (inverseFactorial (succ m)) (qmul (geoSum s m) (power u (succ m)))) :=
  (GaussianRationalFiniteSum.sum_succ diffBody m (pairT s u)).eqTrans
    (qadd_congr (.eqRefl _) (diffBody_at s u m))

theorem scalarSum_factor_diff (s u M : PTm n) : Γ ⊢[PRAAx]
    qsub (scalarSum (qmul s u) M) (qadd qone (qmul s (qsub (scalarSum u M) qone))) ≐
      qmul (qmul s (qsub s qone)) (diffSum s u M) := by
  have all : Γ ⊢[PRAAx] .all (qsub (scalarSum (qmul (Syn.shift s) (Syn.shift u)) (var 0))
      (qadd qone (qmul (Syn.shift s) (qsub (scalarSum (Syn.shift u) (var 0)) qone))) ≐
      qmul (qmul (Syn.shift s) (qsub (Syn.shift s) qone)) (diffSum (Syn.shift s) (Syn.shift u) (var 0))) := by
    ipra_qfind [subst_scalarSum, subst_diffSum, GaussianRationalHorner.subst_qmul,
        GaussianRationalHorner.subst_qadd, GaussianRationalMetric.subst_qsub,
        GaussianRationalSyntheticDivision.subst_qone]
    · have hs0 := scalar_sum_zero (Γ := Γ) (qmul s u)
      have hu0 := scalar_sum_zero (Γ := Γ) u
      have hd0 := diffSum_zero (Γ := Γ) s u
      ipra_gauss_eq with [hs0, hu0, hd0]
    · let s' := Syn.shift s
      let u' := Syn.shift u
      let m0 : PTm (n + 1) := var 0
      let A := scalarSum (qmul s' u') m0
      let B := scalarSum u' m0
      let D := diffSum s' u' m0
      let Δ := (qsub A (qadd qone (qmul s' (qsub B qone))) ≐ qmul (qmul s' (qsub s' qone)) D) :: Γ.map Fm.shift
      let inv := inverseFactorial (succ m0)
      let p := power s' m0
      let g := geoSum s' m0
      let pu := power u' (succ m0)
      let X := qmul inv (qmul (qmul p s') pu)
      let Y := qmul inv pu
      let Z := qmul inv (qmul g pu)
      have hcs := GaussianRationalFiniteSum.sum_canonical (Γ := Δ) scalarBody m0 (qmul s' u')
      have hcu := GaussianRationalFiniteSum.sum_canonical (Γ := Δ) scalarBody m0 u'
      have hcd := diffSum_canonical (Γ := Δ) s' u' m0
      have hinv := inverse_factorial_canonical (Γ := Δ) (succ m0)
      have hps := power_canonical (Γ := Δ) s' m0
      have hpu := power_canonical (Γ := Δ) u' (succ m0)
      have hgs := geoSum_canonical (Γ := Δ) s' m0
      have ss1 := (scalar_sum_succ (Γ := Δ) (qmul s' u') m0).eqTrans
        (qadd_congr (.eqRefl A) (qmul_congr (.eqRefl inv)
          ((power_product (Γ := Δ) s' u' (succ m0)).eqTrans (qmul_congr (power_succ (Γ := Δ) s' m0) (.eqRefl pu)))))
      have su1 := scalar_sum_succ (Γ := Δ) u' m0
      have sd1 := diffSum_succ (Γ := Δ) s' u' m0
      have gmul := geoSum_mul_sub (Γ := Δ) s' m0
      have hreassoc : Δ ⊢[PRAAx] qmul (qmul s' (qsub s' qone)) Z ≐
          qmul (qmul s' Y) (qmul (qsub s' qone) g) := by
        ipra_gauss_eq with [hinv, hgs, hpu]
      have hmulg := qmul_congr (.eqRefl (qmul s' Y)) gmul
      have hfinish : Δ ⊢[PRAAx] qmul (qmul s' Y) (qsub p qone) ≐ qsub X (qmul s' Y) := by
        ipra_gauss_eq with [hinv, hps, hpu]
      have hstep : Δ ⊢[PRAAx] qmul (qmul s' (qsub s' qone)) Z ≐ qsub X (qmul s' Y) :=
        hreassoc.eqTrans (hmulg.eqTrans hfinish)
      have hsplit : Δ ⊢[PRAAx] qsub (qadd A X) (qadd qone (qmul s' (qsub (qadd B Y) qone))) ≐
          qadd (qsub A (qadd qone (qmul s' (qsub B qone)))) (qsub X (qmul s' Y)) := by
        ipra_gauss_eq with [hcs, hcu, qmul_canonical (Γ := Δ) inv (qmul (qmul p s') pu), qmul_canonical (Γ := Δ) inv pu]
      have hdist : Δ ⊢[PRAAx] qadd (qmul (qmul s' (qsub s' qone)) D) (qmul (qmul s' (qsub s' qone)) Z) ≐
          qmul (qmul s' (qsub s' qone)) (qadd D Z) := by
        ipra_gauss_eq with [hcd, qmul_canonical (Γ := Δ) inv (qmul g pu)]
      have hL := qsub_congr ss1 (qadd_congr (.eqRefl qone) (qmul_congr (.eqRefl s') (qsub_congr su1 (.eqRefl qone))))
      have hR := qmul_congr (.eqRefl (qmul s' (qsub s' qone))) sd1
      exact hL.eqTrans (hsplit.eqTrans ((qadd_congr Prf.hyp0 hstep.eqSymm).eqTrans (hdist.eqTrans hR.eqSymm)))
  simpa [subst_scalarSum, subst_diffSum, GaussianRationalHorner.subst_qmul,
    GaussianRationalHorner.subst_qadd, GaussianRationalMetric.subst_qsub,
    GaussianRationalSyntheticDivision.subst_qone] using all.allE M

/-! ## Section 2: Nonnegative real majorant for `diffSum` -/

private def realMajStep : PTm 3 :=
  let dStep := fact (succ (var 0)) * pw (sndT (var 2)) (succ (var 0))
  pairT (fstT (var 1) * dStep + geo3 (var 0) * pw (fstT (var 2)) (succ (var 0)) * sndT (var 1))
    (sndT (var 1) * dStep)

private def realMajF : PR 2 := rec2 (pairT zero one : PTm 1) realMajStep

/-- Rational majorant `(majNum, majDen)` for `diffSum` at `(N_u / D_u)` over `[0, 3]`. -/
def realMajPair (N_u D_u M : PTm n) : PTm n := ap2 realMajF M (pairT N_u D_u)
def majNum (N_u D_u M : PTm n) : PTm n := fstT (realMajPair N_u D_u M)
def majDen (N_u D_u M : PTm n) : PTm n := sndT (realMajPair N_u D_u M)

ipra_subst realMajPair
ipra_subst majNum
ipra_subst majDen

theorem realMajPair_zero (N_u D_u : PTm n) :
    Γ ⊢[PRAAx] realMajPair N_u D_u zero ≐ pairT zero one := by
  simpa [realMajPair, realMajF] using rec2_zero (Γ := Γ) (pairT zero one) realMajStep (pairT N_u D_u)

theorem realMajPair_succ (N_u D_u m : PTm n) :
    Γ ⊢[PRAAx] realMajPair N_u D_u (succ m) ≐
      pairT (majNum N_u D_u m * (fact (succ m) * pw D_u (succ m)) +
          geo3 m * pw N_u (succ m) * majDen N_u D_u m)
        (majDen N_u D_u m * (fact (succ m) * pw D_u (succ m))) := by
  have hbase : Γ ⊢[PRAAx] realMajPair N_u D_u (succ m) ≐
      pairT (majNum N_u D_u m * (fact (succ m) * pw (sndT (pairT N_u D_u)) (succ m)) +
          geo3 m * pw (fstT (pairT N_u D_u)) (succ m) * majDen N_u D_u m)
        (majDen N_u D_u m * (fact (succ m) * pw (sndT (pairT N_u D_u)) (succ m))) := by
    simpa only [realMajPair, realMajF, realMajStep, majNum, majDen, subst_pairT, subst_fstT,
      subst_sndT, subst_geo3, PTm.subst_add, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Products.fact, pw, subst_ap2, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      rec2_succ (Γ := Γ) (pairT zero one) realMajStep m (pairT N_u D_u)
  have hpn : Γ ⊢[PRAAx] pw (fstT (pairT N_u D_u)) (succ m) ≐ pw N_u (succ m) :=
    congrAp2 powF (.eqRefl (succ m)) (fst_pair N_u D_u)
  have hpd : Γ ⊢[PRAAx] pw (sndT (pairT N_u D_u)) (succ m) ≐ pw D_u (succ m) :=
    congrAp2 powF (.eqRefl (succ m)) (snd_pair N_u D_u)
  exact hbase.eqTrans (congrPairT
    (congrAdd (congrMul (.eqRefl _) (congrMul (.eqRefl _) hpd))
      (congrMul (congrMul (.eqRefl _) hpn) (.eqRefl _)))
    (congrMul (.eqRefl _) (congrMul (.eqRefl _) hpd)))

theorem majNum_zero (N_u D_u : PTm n) : Γ ⊢[PRAAx] majNum N_u D_u zero ≐ zero :=
  (congrFst (realMajPair_zero N_u D_u)).eqTrans (fst_pair zero one)

theorem majDen_zero (N_u D_u : PTm n) : Γ ⊢[PRAAx] majDen N_u D_u zero ≐ one :=
  (congrSnd (realMajPair_zero N_u D_u)).eqTrans (snd_pair zero one)

theorem majNum_succ (N_u D_u m : PTm n) : Γ ⊢[PRAAx]
    majNum N_u D_u (succ m) ≐
      majNum N_u D_u m * (fact (succ m) * pw D_u (succ m)) +
        geo3 m * pw N_u (succ m) * majDen N_u D_u m :=
  (congrFst (realMajPair_succ N_u D_u m)).eqTrans (fst_pair _ _)

theorem majDen_succ (N_u D_u m : PTm n) : Γ ⊢[PRAAx]
    majDen N_u D_u (succ m) ≐ majDen N_u D_u m * (fact (succ m) * pw D_u (succ m)) :=
  (congrSnd (realMajPair_succ N_u D_u m)).eqTrans (snd_pair _ _)

theorem majDen_pos (N_u D_u M : PTm n) (hD : Γ ⊢[PRAAx] le one D_u) :
    Γ ⊢[PRAAx] le one (majDen N_u D_u M) := by
  have hdSh : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift D_u) := by
    simpa [Fm.shift, Syn.shift, subst_le] using hD.shift
  have all : Γ ⊢[PRAAx] .all (le one (majDen (Syn.shift N_u) (Syn.shift D_u) (var 0))) := by
    ipra_qfind (le_QF _ _) [subst_le, subst_majDen]
    · exact le_congr (.eqRefl one) (majDen_zero N_u D_u).eqSymm (le_refl one)
    · let Δ := le one (majDen (Syn.shift N_u) (Syn.shift D_u) (var 0)) :: Γ.map Fm.shift
      have hfac := factorial_positive (Γ := Δ) (succ (var 0))
      have hpow := power_positive (Γ := Δ) (Syn.shift D_u) (succ (var 0)) hdSh.wk
      exact le_congr (.eqRefl one) (majDen_succ (Γ := Δ) _ _ _).eqSymm
        (positive_product _ _ Prf.hyp0 (positive_product _ _ hfac hpow))
  simpa [subst_le, subst_majDen] using all.allE M

private theorem radius_add (A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qadd (radiusPoint A B) (radiusPoint C D) ≐ radiusPoint (A * D + C * B) (B * D) := by
  have hBD := positive_product B D hB hD
  have hc1 := qadd_canonical (Γ := Γ) (radiusPoint A B) (radiusPoint C D)
  have hc2 := ofGaussian_canonical (Γ := Γ) (radiusNumerator (A * D + C * B)) (B * D) hBD
  have h1 := radius_represents A B hB
  have h2 := radius_represents C D hD
  have hsum := radius_represents (A * D + C * B) (B * D) hBD
  ipra_gauss_eq with [hc1, hc2, h1, h2, hsum]

theorem inverseFactorial_eq_radiusPoint (j : PTm n) :
    Γ ⊢[PRAAx] inverseFactorial j ≐ radiusPoint one (fact j) := by
  have hfj := factorial_positive (Γ := Γ) j
  have hc1 := inverse_factorial_canonical (Γ := Γ) j
  have hc2 := ofGaussian_canonical (Γ := Γ) (radiusNumerator one) (fact j) hfj
  have hr1 := inverse_factorial_represents (Γ := Γ) j
  have hr2 := radius_represents (Γ := Γ) one (fact j) hfj
  ipra_gauss_eq with [hc1, hc2, hr1, hr2]

theorem geoSum_at_three (m : PTm n) :
    Γ ⊢[PRAAx] geoSum (radiusPoint (num 3) one) m ≐ radiusPoint (geo3 m) one := by
  have all : Γ ⊢[PRAAx] .all (geoSum (radiusPoint (num 3) one) (var 0) ≐ radiusPoint (geo3 (var 0)) one) := by
    ipra_qfind [subst_geoSum, subst_geo3, subst_radiusPoint]
    · have hr0 : Γ ⊢[PRAAx] radiusPoint (zero : PTm n) one ≐ qzero := by
        have hcz := ofGaussian_canonical (Γ := Γ) (radiusNumerator (zero : PTm n)) one (le_refl one)
        have hr := radius_represents (Γ := Γ) zero one (le_refl one)
        ipra_gauss_eq with [hcz, qzero_canonical (Γ := Γ), hr, zero_represents (Γ := Γ) one]
      exact (geoSum_zero _).eqTrans ((radius_congr (geo3_zero (Γ := Γ)) (.eqRefl one)).eqTrans hr0).eqSymm
    · let Δ := (geoSum (radiusPoint (num 3) one) (var 0) ≐ radiusPoint (geo3 (var 0)) one) :: Γ.map Fm.shift
      have hp : Δ ⊢[PRAAx] power (radiusPoint (num 3) one) (var 0) ≐ radiusPoint (pw (num 3) (var 0)) one :=
        (radius_power (num 3) one (var 0) (le_refl one)).eqTrans
          (radius_congr (.eqRefl _) (pw_base_one (var 0)))
      have had := (qadd_congr Prf.hyp0 hp).eqTrans
        (radius_add (geo3 (var 0)) one (pw (num 3) (var 0)) one (le_refl one) (le_refl one))
      have rEq : Δ ⊢[PRAAx] radiusPoint (geo3 (var 0) * one + pw (num 3) (var 0) * one) (one * one) ≐
          radiusPoint (geo3 (succ (var 0))) one :=
        radius_congr (by have e := natEq (geo3_succ (Γ := Δ) (var 0)); apply deriveNat; ipra_simps; rw [e]; ring) (one_mul one)
      exact (geoSum_succ _ _).eqTrans (had.eqTrans rEq)
  simpa [subst_geoSum, subst_geo3, subst_radiusPoint] using all.allE m

theorem diffSum_at_three_eq (N_u D_u M : PTm n) (hD : Γ ⊢[PRAAx] le one D_u) :
    Γ ⊢[PRAAx] diffSum (radiusPoint (num 3) one) (radiusPoint N_u D_u) M ≐
      radiusPoint (majNum N_u D_u M) (majDen N_u D_u M) := by
  have hdSh : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift D_u) := by
    simpa [Fm.shift, Syn.shift, subst_le] using hD.shift
  have all : Γ ⊢[PRAAx] .all (diffSum (radiusPoint (num 3) one) (radiusPoint (Syn.shift N_u) (Syn.shift D_u)) (var 0) ≐
      radiusPoint (majNum (Syn.shift N_u) (Syn.shift D_u) (var 0)) (majDen (Syn.shift N_u) (Syn.shift D_u) (var 0))) := by
    ipra_qfind [subst_diffSum, subst_majNum, subst_majDen, subst_radiusPoint]
    · have hz0 : Γ ⊢[PRAAx] radiusPoint (zero : PTm n) one ≐ qzero := by
        have hc := ofGaussian_canonical (Γ := Γ) (radiusNumerator (zero : PTm n)) one (le_refl one)
        have hr := radius_represents (Γ := Γ) zero one (le_refl one)
        ipra_gauss_eq with [hc, qzero_canonical (Γ := Γ), hr, zero_represents (Γ := Γ) one]
      exact (diffSum_zero _ _).eqTrans ((hz0.eqSymm).eqTrans (radius_congr (majNum_zero N_u D_u).eqSymm (majDen_zero N_u D_u).eqSymm))
    · let Δ := (diffSum (radiusPoint (num 3) one) (radiusPoint (Syn.shift N_u) (Syn.shift D_u)) (var 0) ≐
          radiusPoint (majNum (Syn.shift N_u) (Syn.shift D_u) (var 0)) (majDen (Syn.shift N_u) (Syn.shift D_u) (var 0))) ::
        Γ.map Fm.shift
      have hfac := factorial_positive (Γ := Δ) (succ (var 0))
      have hpowD := power_positive (Γ := Δ) (Syn.shift D_u) (succ (var 0)) hdSh.wk
      have hdenM := majDen_pos (Γ := Δ) (Syn.shift N_u) (Syn.shift D_u) (var 0) hdSh.wk
      have hinv := inverseFactorial_eq_radiusPoint (succ (var 0)) (Γ := Δ)
      have hgeo := geoSum_at_three (var 0) (Γ := Δ)
      have hpow := radius_power (Γ := Δ) (Syn.shift N_u) (Syn.shift D_u) (succ (var 0)) hdSh.wk
      have hprod1 := (qmul_congr hgeo hpow).eqTrans
        (radius_multiply (geo3 (var 0)) one (pw (Syn.shift N_u) (succ (var 0))) (pw (Syn.shift D_u) (succ (var 0)))
          (le_refl one) hpowD)
      have hprod2 := (qmul_congr hinv hprod1).eqTrans
        (radius_multiply one (fact (succ (var 0))) _ (one * pw (Syn.shift D_u) (succ (var 0))) hfac
          (positive_product one _ (le_refl one) hpowD))
      have hd1 : Δ ⊢[PRAAx] le one (fact (succ (var 0)) * (one * pw (Syn.shift D_u) (succ (var 0)))) :=
        positive_product _ _ hfac (positive_product one _ (le_refl one) hpowD)
      have hsum := (qadd_congr Prf.hyp0 hprod2).eqTrans
        (radius_add (majNum _ _ _) (majDen _ _ _) _ _ hdenM hd1)
      refine (diffSum_succ _ _ _).eqTrans (hsum.eqTrans (radius_congr ?_ ?_))
      · have mEq := natEq (majNum_succ (Γ := Δ) (Syn.shift N_u) (Syn.shift D_u) (var 0))
        apply deriveNat; ipra_simps; rw [mEq]; ring
      · have dEq := natEq (majDen_succ (Γ := Δ) (Syn.shift N_u) (Syn.shift D_u) (var 0))
        apply deriveNat; ipra_simps; rw [dEq]; ring
  simpa [subst_diffSum, subst_majNum, subst_majDen, subst_radiusPoint] using all.allE M

theorem diffSum_bounded (s N_u D_u M : PTm n) (hD : Γ ⊢[PRAAx] le one D_u)
    (hs : Γ ⊢[PRAAx] bounded s (num 3) one) :
    Γ ⊢[PRAAx] bounded (diffSum s (radiusPoint N_u D_u) M) (majNum N_u D_u M) (majDen N_u D_u M) := by
  have hdSh : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift D_u) := by
    simpa [Fm.shift, Syn.shift, subst_le] using hD.shift
  have hsSh : Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift s) (num 3) one := by
    simpa [Fm.shift, Syn.shift, subst_bounded] using hs.shift
  have all : Γ ⊢[PRAAx] .all (bounded (diffSum (Syn.shift s) (radiusPoint (Syn.shift N_u) (Syn.shift D_u)) (var 0))
      (majNum (Syn.shift N_u) (Syn.shift D_u) (var 0)) (majDen (Syn.shift N_u) (Syn.shift D_u) (var 0))) := by
    ipra_qfind (le_QF _ _) [subst_bounded, subst_diffSum, subst_majNum, subst_majDen, subst_radiusPoint]
    · exact bound_congr (diffSum_zero s _).eqSymm (majNum_zero N_u D_u).eqSymm (majDen_zero N_u D_u).eqSymm
        (GaussianMonicResidualRadius.zero_bounded zero one (le_refl one))
    · let Δ := bounded (diffSum (Syn.shift s) (radiusPoint (Syn.shift N_u) (Syn.shift D_u)) (var 0))
          (majNum (Syn.shift N_u) (Syn.shift D_u) (var 0)) (majDen (Syn.shift N_u) (Syn.shift D_u) (var 0)) ::
        Γ.map Fm.shift
      have hfac := factorial_positive (Γ := Δ) (succ (var 0))
      have hdWk : Δ ⊢[PRAAx] le one (Syn.shift D_u) := hdSh.wk
      have hsWk : Δ ⊢[PRAAx] bounded (Syn.shift s) (num 3) one := hsSh.wk
      have hpowD := power_positive (Γ := Δ) (Syn.shift D_u) (succ (var 0)) hdWk
      have hdenM := majDen_pos (Γ := Δ) (Syn.shift N_u) (Syn.shift D_u) (var 0) hdWk
      have hbInv : Δ ⊢[PRAAx] bounded (inverseFactorial (succ (var 0))) one (fact (succ (var 0))) :=
        bound_congr (inverseFactorial_eq_radiusPoint (succ (var 0))).eqSymm (.eqRefl one) (.eqRefl _)
          (radius_bounded one _ hfac)
      have hbGeo := geoSum_bound (Γ := Δ) (Syn.shift s) (var 0) hsWk
      have hbPow := bounded_power (Γ := Δ) (radiusPoint (Syn.shift N_u) (Syn.shift D_u))
        (Syn.shift N_u) (Syn.shift D_u) (succ (var 0)) hdWk (radius_bounded _ _ hdWk)
      have hbProd1 := bounded_product_one_left hpowD hbGeo hbPow
      have hbProd2 := bounded_product _ _ _ _ _ _ hfac hpowD hbInv hbProd1
      have hsum := bounded_sum _ _ _ _ _ _ hdenM (positive_product _ _ hfac hpowD) Prf.hyp0 hbProd2
      refine bound_congr (diffSum_succ _ _ _).eqSymm ?_ ?_ hsum
      · have mEq := natEq (majNum_succ (Γ := Δ) (Syn.shift N_u) (Syn.shift D_u) (var 0))
        apply deriveNat; ipra_simps; rw [mEq]; ring
      · have dEq := natEq (majDen_succ (Γ := Δ) (Syn.shift N_u) (Syn.shift D_u) (var 0))
        apply deriveNat; ipra_simps; exact dEq.symm
  simpa [subst_bounded, subst_diffSum, subst_majNum, subst_majDen, subst_radiusPoint] using all.allE M

/-! ## Section 3: Constant-radius (`88`) exponential comparison & `sharp_ratio_error` -/

private theorem harmonic_domain (k : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] GaussianHarmonicIntegerExponential.source (succ k) k one two := by
  have hk1 : Γ ⊢[PRAAx] le one (succ k) := le_trans hk (le_succ_self k)
  have hl : Γ ⊢[PRAAx] le k (one * succ k) :=
    le_congr (.eqRefl k) (one_mul _).eqSymm (le_succ_self k)
  have hu : Γ ⊢[PRAAx] le (succ k) (two * k) := by
    ipra_le sl hk
  exact .andI (le_refl one) (.andI (.andI hk1 hk) (.andI hl hu))

private theorem radius_one_two_eq :
    Γ ⊢[PRAAx] GaussianHarmonicLogarithmName.radius (one : PTm n) two ≐ num 29 := by
  unfold GaussianHarmonicLogarithmName.radius GaussianCompactLogarithmBounds.radius
  ipra_ring

private theorem scaled_radius_one_eq :
    Γ ⊢[PRAAx] GaussianNamedNaturalScale.radius (one : PTm n) (GaussianHarmonicLogarithmName.radius one two) ≐ num 30 := by
  unfold GaussianNamedNaturalScale.radius
  exact (congrAdd (congrMul (.eqRefl one) radius_one_two_eq) (.eqRefl one)).eqTrans (by ipra_ring)

private theorem scaled_radius_three_eq :
    Γ ⊢[PRAAx] GaussianNamedNaturalScale.radius (num 3 : PTm n) (GaussianHarmonicLogarithmName.radius one two) ≐ num 88 := by
  unfold GaussianNamedNaturalScale.radius
  exact (congrAdd (congrMul (.eqRefl (num 3)) radius_one_two_eq) (.eqRefl one)).eqTrans (by ipra_ring)

private def hExpF : PR 2 := GaussianBoundedConstantProductName.nameF GaussianHarmonicLogarithmName.nameF
private def hExpData (k s : PTm n) : PTm n :=
  GaussianBoundedConstantProductName.data (num 3) s (GaussianHarmonicLogarithmName.data (succ k) k)

private def uMesh (q : PTm n) : PTm n := GammaEulerConstantName.mesh (GaussianHarmonicLogarithmName.clock q)
private def uHoriz (q k : PTm n) : PTm n := horizon (succ k) k (uMesh q)
private def uNum (q k : PTm n) : PTm n :=
  monus (AnalyticNumberTheory.Harmonic.S (uMesh q * succ k) (fact (uHoriz q k)))
    (AnalyticNumberTheory.Harmonic.S (uMesh q * k) (fact (uHoriz q k)))
private def uDen (q k : PTm n) : PTm n := fact (uHoriz q k)

private theorem uDen_pos (q k : PTm n) : Γ ⊢[PRAAx] le one (uDen q k) := by
  dsimp only [uDen]
  exact GammaEulerMesh.factorial_positive _

private theorem harmonic_sample_radiusPoint (q k : PTm n) :
    Γ ⊢[PRAAx] sample q (succ k) k ≐ radiusPoint (uNum q k) (uDen q k) := by
  let Q := uMesh q
  let L := uHoriz q k
  let F := uDen q k
  let iv := common (succ k) k Q L
  have hF : Γ ⊢[PRAAx] le one F := uDen_pos q k
  have order := AnalyticNumberTheory.HarmonicChebyshev.S_mono (Γ := Γ) F
    (le_congr (mul_comm _ _) (mul_comm _ _) (mul_le_mul_right Q (le_succ_self k)))
  have hDiff : Γ ⊢[PRAAx] AnalyticNumberTheory.Harmonic.S (Q * succ k) F ≐
      AnalyticNumberTheory.Harmonic.S (Q * k) F + uNum q k := eq_add_of_le order
  have repIv := RationalGaussianEmbedding.embed_from_representation (Γ := Γ) iv
    (RationalHarmonicInterval.numerator (succ k) k Q L) F (common_value (Γ := Γ) (succ k) k Q L)
  have heq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (RationalGaussianEmbedding.native (RationalHarmonicInterval.numerator (succ k) k Q L))
      (radiusNumerator (uNum q k)) := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [RationalGaussianEmbedding.native, radiusNumerator, RationalHarmonicInterval.numerator,
        ComplexLogarithmRemainder.eval_re_code, ZT.toZ_ofNat]
      have e := natEq hDiff
      change Groth.ι (IPRA.Q.mk Γ (AnalyticNumberTheory.Harmonic.S (Q * succ k) F)) -
          Groth.ι (IPRA.Q.mk Γ (AnalyticNumberTheory.Harmonic.S (Q * k) F)) =
        Groth.ι (IPRA.Q.mk Γ (uNum q k))
      ipra_simps
      linear_combination e
    · simp only [RationalGaussianEmbedding.native, radiusNumerator, RationalHarmonicInterval.numerator,
        ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat]
  have hc1 := RationalGaussianEmbedding.embed_canonical (Γ := Γ) iv
  have hc2 := ofGaussian_canonical (Γ := Γ) (radiusNumerator (uNum q k)) F hF
  have rep2 := represents_congr (.eqRefl _) heq (.eqRefl _) repIv
  have uniq := canonical_unique _ _ _ F hc1 hc2 hF rep2 (radius_represents _ _ hF)
  exact (sample_at q (succ k) k).eqTrans uniq

private theorem hExpF_input (k s : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hs3 : Γ ⊢[PRAAx] bounded s (num 3) one) :
    Γ ⊢[PRAAx] input hExpF (num 88) (hExpData k s) := by
  have hs_dom := harmonic_domain k hk
  have hb_in : Γ ⊢[PRAAx] GaussianBoundedConstantProductName.input nameF (num 3) s (data (succ k) k) :=
    .andI (name_regular (succ k) k hs_dom.andE₂.andE₁) hs3
  refine .andI (GaussianBoundedConstantProductName.name_regular nameF (num 3) s (data (succ k) k) hb_in) (.allI ?_)
  have hkSh : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift k) := by simpa [Fm.shift, Syn.shift] using hk.shift
  have hsSh : Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift s) (num 3) one := by
    simpa [Fm.shift, Syn.shift, subst_bounded] using hs3.shift
  have domSh := harmonic_domain (Syn.shift k) hkSh
  let q' := GaussianBoundedConstantProductName.clock (var 0 : PTm (n + 1)) (num 3)
  have hlog := compact_sample_bound q' (succ (Syn.shift k)) (Syn.shift k) one two (le_refl one) domSh.andE₂
  have hlog29 : Γ.map Fm.shift ⊢[PRAAx] bounded (sample q' (succ (Syn.shift k)) (Syn.shift k)) (num 29) one :=
    bound_congr (.eqRefl _) radius_one_two_eq (.eqRefl one) hlog
  have hprod := bounded_product_one hsSh hlog29
  have hsamp := GaussianBoundedConstantProductName.sample_at (Γ := Γ.map Fm.shift) nameF (var 0 : PTm (n + 1)) (num 3) (Syn.shift s)
    (data (succ (Syn.shift k)) (Syn.shift k))
  have h88 : Γ.map Fm.shift ⊢[PRAAx] bounded (GaussianBoundedConstantProductName.sample nameF (var 0 : PTm (n + 1)) (num 3) (Syn.shift s)
      (data (succ (Syn.shift k)) (Syn.shift k))) (num 88) one :=
    bounded_radius_mono_one (show Γ.map Fm.shift ⊢[PRAAx] le (num 3 * num 29) (num 88) by ipra_le!)
      (bound_congr hsamp.eqSymm (.eqRefl _) (.eqRefl one) hprod)
  simpa [boundedSamples, hExpF, hExpData, GaussianBoundedConstantProductName.sample,
    GaussianBoundedConstantProductName.subst_data, subst_data, Syn.shift, subst_bounded] using h88

private theorem ratio_cross_hExp (k s : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hs3 : Γ ⊢[PRAAx] bounded s (num 3) one) :
    Γ ⊢[PRAAx] crossEquivalent ratioF (GaussianRadiusExponentialName.nameF hExpF)
      (ratioData k s (num 3)) (GaussianRadiusExponentialName.data (num 88) (hExpData k s)) := by
  have hs_dom := harmonic_domain k hk
  have hs_src := hs_dom.andE₂.andE₁
  have hrLog := GaussianPositiveRationalLogarithm.name_regular (succ k) k hs_src
  have hhLog := name_regular (succ k) k hs_src
  have ratio_in : Γ ⊢[PRAAx] GaussianBoundedConstantProductName.input logF
      (PrincipalWeightRatioName.amplification k (num 3)) s (GaussianPositiveRationalLogarithm.data (succ k) k) :=
    .andI hrLog (bounded_radius_mono_one (le_add_left _ _) hs3)
  have h_in : Γ ⊢[PRAAx] GaussianBoundedConstantProductName.input nameF (num 3) s (data (succ k) k) :=
    .andI hhLog hs3
  have p1 := GaussianBoundedConstantProductName.ordinary_product_identity logF
    (PrincipalWeightRatioName.amplification k (num 3)) s (GaussianPositiveRationalLogarithm.data (succ k) k) ratio_in
  have p2 := multiply_equivalent constantF constantF logF nameF s s
    (GaussianPositiveRationalLogarithm.data (succ k) k) (data (succ k) k)
    (constant_regular s) (constant_regular s) hrLog hhLog
    (diagonal_refl constantF s) (cross_to_diagonal _ _ _ _ (cross_original (succ k) k hs_src))
  have p3 := cross_symm _ _ _ _ (GaussianBoundedConstantProductName.ordinary_product_identity nameF (num 3) s (data (succ k) k) h_in)
  have hExpEq := cross_trans _ _ _ _ _ _ p1 (cross_trans _ _ _ _ _ _ p2 p3)
  exact independent_radii_proper ratioExponentF hExpF
    (GaussianNameBounds.U ratioExponentF (ratioExponentData k s (num 3))) (num 88)
    (ratioExponentData k s (num 3)) (hExpData k s)
    (exponential_input ratioExponentF (ratioExponentData k s (num 3)) (ratio_exponent_regular k s (num 3) hk hs3))
    (hExpF_input k s hk hs3) hExpEq

private theorem index_mono_radius (R S p : PTm n) (h : Γ ⊢[PRAAx] le R S) :
    Γ ⊢[PRAAx] le (index R p) (index S p) := by
  have hc : Γ ⊢[PRAAx] le (cutoff R (p + num 4)) (cutoff S (p + num 4)) := by
    ipra_le! with [h] using [cutoff, ExponentialTail.Nt]
  have h1 := last_successor (Γ := Γ) R (p + num 4)
  have h2 := last_successor (Γ := Γ) S (p + num 4)
  have hs : Γ ⊢[PRAAx] le (succ (index R p)) (succ (index S p)) := le_congr h1.eqSymm h2.eqSymm hc
  ipra_le sl hs

private theorem inputPrecision_mono_radius (R S p : PTm n) (h : Γ ⊢[PRAAx] le R S) :
    Γ ⊢[PRAAx] le (inputPrecision R p) (inputPrecision S p) := by
  unfold inputPrecision
  exact add_le_add_left (p + num 4)
    (AnalyticNumberTheory.PhiLower.le_mul_mono (add_le_add_right two h) (index_mono_radius R S p h))

private theorem inputPrecision_congr {R S : PTm n} (p : PTm n) (h : Γ ⊢[PRAAx] R ≐ S) :
    Γ ⊢[PRAAx] inputPrecision R p ≐ inputPrecision S p := by
  ipra_congr (inputPrecision (var 0) (var 1) : PTm 2) with [h, .eqRefl p]

private theorem index_congr_radius {R S : PTm n} (p : PTm n) (h : Γ ⊢[PRAAx] R ≐ S) :
    Γ ⊢[PRAAx] index R p ≐ index S p := by
  ipra_congr (index (var 0) (var 1) : PTm 2) with [h, .eqRefl p]

private theorem natural_point_eq_radiusPoint (t : PTm n) :
    Γ ⊢[PRAAx] naturalPoint t ≐ radiusPoint t one := by
  have hc1 := GaussianRationalHorner.ofGaussian_canonical (Γ := Γ) (ComplexLogarithmRemainder.scale t oneCode) one (le_refl one)
  have hc2 := ofGaussian_canonical (Γ := Γ) (radiusNumerator t) one (le_refl one)
  have rep1 := GaussianRationalNaturalScale.natural_point_represents (Γ := Γ) t
  have rep2 := radius_represents (Γ := Γ) t one (le_refl one)
  have heq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.scale t oneCode) (radiusNumerator t) := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [radiusNumerator, ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code,
        GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
        GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one, ZT.toZ_ofNat,
        LeanProofs.IPRA.Q.mk_zero, map_zero] <;>
      ring
  exact canonical_unique _ _ _ one hc1 hc2 (le_refl one)
    (represents_congr (.eqRefl _) heq (.eqRefl _) rep1) rep2

private theorem ratio_vs_scalarSum (k s p : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hs3 : Γ ⊢[PRAAx] bounded s (num 3) one) :
    let M := index (num 88) p
    let q_log := GaussianBoundedConstantProductName.clock (inputPrecision (num 88) p) (num 3)
    let u := sample q_log (succ k) k
    Γ ⊢[PRAAx] distanceBounded (ap2 ratioF p (ratioData k s (num 3))) (scalarSum (qmul s u) M) two (unit p) := by
  intro M q_log u
  have cross := cross_at _ _ _ _ p p (ratio_cross_hExp k s hk hs3)
  have dist2 := distance_two_errors_same (unit_positive p) cross
  have sAt1 := GaussianRadiusExponentialName.sample_at (Γ := Γ) hExpF (num 88) p (hExpData k s)
  have sAt2 := GaussianBoundedConstantProductName.sample_at (Γ := Γ) nameF (inputPrecision (num 88) p) (num 3) s (data (succ k) k)
  have sumEq := sAt1.eqTrans (sum_index_congr scalarBody (congrSucc (.eqRefl M)) sAt2)
  exact distance_congr (.eqRefl _) sumEq (.eqRefl _) (.eqRefl _) dist2

private theorem scalarSum_u_close (k p : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let M := index (num 88) p
    let q_log := GaussianBoundedConstantProductName.clock (inputPrecision (num 88) p) (num 3)
    let u := sample q_log (succ k) k
    Γ ⊢[PRAAx] distanceBounded (scalarSum u M) (rationalPower (succ k) k one) (num 4) (unit p) := by
  intro M q_log u
  let M₁ := index (num 30) p
  let r₁ := inputPrecision (num 30) p
  let r₀ := inputPrecision (num 88) p
  let q₁ := scaledQuery p one one two
  let u₁ := sample q₁ (succ k) k
  have hs_dom := harmonic_domain k hk
  have hb_u : Γ ⊢[PRAAx] bounded u (num 30) one :=
    bounded_radius_mono_one (by ipra_le! : Γ ⊢[PRAAx] le (num 29) (num 30))
      (bound_congr (.eqRefl _) radius_one_two_eq (.eqRefl one)
        (compact_sample_bound q_log (succ k) k one two (le_refl one) hs_dom.andE₂))
  have hb_u1 : Γ ⊢[PRAAx] bounded u₁ (num 30) one :=
    bounded_radius_mono_one (by ipra_le! : Γ ⊢[PRAAx] le (num 29) (num 30))
      (bound_congr (.eqRefl _) radius_one_two_eq (.eqRefl one)
        (compact_sample_bound q₁ (succ k) k one two (le_refl one) hs_dom.andE₂))
  have hMle : Γ ⊢[PRAAx] le M₁ M := index_mono_radius (num 30) (num 88) p (by ipra_le!)
  have hTail0 := scalar_cutoff_distance u (num 30) (p + num 4) (monus M M₁) hb_u
  have hTail1 : Γ ⊢[PRAAx] distanceBounded (scalarSum u M) (scalarSum u M₁) one (unit p) :=
    distance_radius_mono_den (unit_positive p)
      (unit_monotone (show Γ ⊢[PRAAx] le p (p + num 4 + num 3) by ipra_le!))
      (distance_congr (sum_index_congr scalarBody (congrSucc (eq_add_of_le hMle).eqSymm) (.eqRefl u))
        (.eqRefl _) (.eqRefl _) (.eqRefl _) hTail0)
  have hr10 : Γ ⊢[PRAAx] le r₁ r₀ := inputPrecision_mono_radius (num 30) (num 88) p (by ipra_le!)
  have hr_qlog : Γ ⊢[PRAAx] le r₁ q_log := le_trans hr10 (le_add_right r₀ _)
  have hq1_eq : Γ ⊢[PRAAx] inputPrecision (GaussianNamedNaturalScale.radius one (GaussianHarmonicLogarithmName.radius one two)) p ≐ r₁ :=
    inputPrecision_congr p scaled_radius_one_eq
  have hr_q1 : Γ ⊢[PRAAx] le r₁ q₁ :=
    le_congr hq1_eq (.eqRefl _) (GaussianNamedNaturalScale.clock_later _ one)
  have hreg := GaussianNameEquivalence.point_at nameF (data (succ k) k) q_log q₁
    (name_regular (succ k) k hs_dom.andE₂.andE₁)
  have hnear := distance_two_errors_same (unit_positive r₁)
    (distance_at_earlier_precisions r₁ r₁ q_log q₁ hr_qlog hr_q1 hreg)
  have hLip := scalar_sum_lipschitz u u₁ (num 30) two (unit r₁) M₁ (unit_positive r₁) hb_u hb_u1 hnear
  have hpb1 := precision_budget (Γ := Γ) (num 30) p
  have hLip1 : Γ ⊢[PRAAx] distanceBounded (scalarSum u M₁) (scalarSum u₁ M₁) one (unit p) :=
    distance_radius_mono _ _ _ _ one (unit p) (unit_positive r₁) (unit_positive p)
      (by ipra_le! with [hpb1] using [M₁, r₁]) hLip
  have hScaleOne : Γ ⊢[PRAAx] scalarSum u₁ M₁ ≐ ap2 scaledExpF p (scaledData one (succ k) k one two) :=
    (sum_index_congr scalarBody (congrSucc (index_congr_radius p scaled_radius_one_eq).eqSymm)
      (natScale_one_canonical u₁ (sample_real q₁ (succ k) k).andE₁).eqSymm).eqTrans
      (scaled_sample_finite p one (succ k) k one two).eqSymm
  have hExpCross := cross_at _ _ _ _ p p (scaled_integer_power one (succ k) k one two hs_dom)
  have hExp2 : Γ ⊢[PRAAx] distanceBounded (scalarSum u₁ M₁) (rationalPower (succ k) k one) two (unit p) :=
    distance_congr hScaleOne.eqSymm (constant_at p _) (.eqRefl _) (.eqRefl _)
      (distance_two_errors_same (unit_positive p) hExpCross)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ two (unit p) (unit_positive p)
      (distance_triangle_same _ _ _ one one (unit p) (unit_positive p) hTail1 hLip1) hExp2)

private theorem scalarSum_u3_close (k p : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let M := index (num 88) p
    let q_log := GaussianBoundedConstantProductName.clock (inputPrecision (num 88) p) (num 3)
    let u := sample q_log (succ k) k
    Γ ⊢[PRAAx] distanceBounded (scalarSum (natScale (num 3) u) M) (rationalPower (succ k) k (num 3)) (num 4) (unit p) := by
  intro M q_log u
  let r₀ := inputPrecision (num 88) p
  let q₃ := scaledQuery p (num 3) one two
  let u₃ := sample q₃ (succ k) k
  have hs_dom := harmonic_domain k hk
  have hb_u : Γ ⊢[PRAAx] bounded u (num 29) one :=
    bound_congr (.eqRefl _) radius_one_two_eq (.eqRefl one)
      (compact_sample_bound q_log (succ k) k one two (le_refl one) hs_dom.andE₂)
  have hb_u3 : Γ ⊢[PRAAx] bounded u₃ (num 29) one :=
    bound_congr (.eqRefl _) radius_one_two_eq (.eqRefl one)
      (compact_sample_bound q₃ (succ k) k one two (le_refl one) hs_dom.andE₂)
  have hb_three : Γ ⊢[PRAAx] bounded (naturalPoint (num 3)) (num 3) one :=
    bound_congr (natural_point_eq_radiusPoint (num 3)).eqSymm (.eqRefl _) (.eqRefl one)
      (radius_bounded (num 3) one (le_refl one))
  have hb_3u : Γ ⊢[PRAAx] bounded (natScale (num 3) u) (num 88) one :=
    bounded_radius_mono_one (by ipra_le! : Γ ⊢[PRAAx] le (num 3 * num 29) (num 88))
      (bound_congr (natScale_as_product (num 3) u).eqSymm (.eqRefl _) (one_mul one)
        (bounded_product _ _ _ one _ one (le_refl one) (le_refl one) hb_three hb_u))
  have hb_3u3 : Γ ⊢[PRAAx] bounded (natScale (num 3) u₃) (num 88) one :=
    bounded_radius_mono_one (by ipra_le! : Γ ⊢[PRAAx] le (num 3 * num 29) (num 88))
      (bound_congr (natScale_as_product (num 3) u₃).eqSymm (.eqRefl _) (one_mul one)
        (bounded_product _ _ _ one _ one (le_refl one) (le_refl one) hb_three hb_u3))
  have hr_qlog : Γ ⊢[PRAAx] le r₀ q_log := le_add_right r₀ _
  have hq3_eq : Γ ⊢[PRAAx] inputPrecision (GaussianNamedNaturalScale.radius (num 3) (GaussianHarmonicLogarithmName.radius one two)) p ≐ r₀ :=
    inputPrecision_congr p scaled_radius_three_eq
  have hr_q3 : Γ ⊢[PRAAx] le r₀ q₃ :=
    le_congr hq3_eq (.eqRefl _) (GaussianNamedNaturalScale.clock_later _ (num 3))
  have hreg := GaussianNameEquivalence.point_at nameF (data (succ k) k) q_log q₃
    (name_regular (succ k) k hs_dom.andE₂.andE₁)
  have hnear := distance_two_errors_same (unit_positive r₀)
    (distance_at_earlier_precisions r₀ r₀ q_log q₃ hr_qlog hr_q3 hreg)
  have hmul : Γ ⊢[PRAAx] distanceBounded (natScale (num 3) u) (natScale (num 3) u₃) (num 6) (unit r₀) :=
    distance_congr (natScale_as_product (num 3) u).eqSymm (natScale_as_product (num 3) u₃).eqSymm
      (by ipra_ring) (.eqRefl _) (distance_mul_left_one (unit_positive r₀) hb_three hnear)
  have hLip := scalar_sum_lipschitz (natScale (num 3) u) (natScale (num 3) u₃) (num 88) (num 6) (unit r₀) M
    (unit_positive r₀) hb_3u hb_3u3 hmul
  have hpb := precision_budget (Γ := Γ) (num 88) p
  have hLip2 : Γ ⊢[PRAAx] distanceBounded (scalarSum (natScale (num 3) u) M) (scalarSum (natScale (num 3) u₃) M) two (unit p) :=
    distance_radius_mono _ _ _ _ two (unit p) (unit_positive r₀) (unit_positive p)
      (by ipra_le! with [hpb] using [M, r₀]) hLip
  have hScaleThree : Γ ⊢[PRAAx] scalarSum (natScale (num 3) u₃) M ≐ ap2 scaledExpF p (scaledData (num 3) (succ k) k one two) :=
    (sum_index_congr scalarBody (congrSucc (index_congr_radius p scaled_radius_three_eq).eqSymm) (.eqRefl _)).eqTrans
      (scaled_sample_finite p (num 3) (succ k) k one two).eqSymm
  have hExpCross := cross_at _ _ _ _ p p (scaled_integer_power (num 3) (succ k) k one two hs_dom)
  have hExp2 : Γ ⊢[PRAAx] distanceBounded (scalarSum (natScale (num 3) u₃) M) (rationalPower (succ k) k (num 3)) two (unit p) :=
    distance_congr hScaleThree.eqSymm (constant_at p _) (.eqRefl _) (.eqRefl _)
      (distance_two_errors_same (unit_positive p) hExpCross)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ two two (unit p) (unit_positive p) hLip2 hExp2)

private theorem rationalPower_eq_radiusPoint (k m : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] rationalPower (succ k) k m ≐ radiusPoint (pw (succ k) m) (pw k m) := by
  have hden : Γ ⊢[PRAAx] le one (pw k m) := power_positive k m hk
  have hc1 := RationalGaussianEmbedding.embed_canonical (Γ := Γ) (RationalNonnegativePowers.power (succ k) k m)
  have hc2 := ofGaussian_canonical (Γ := Γ) (radiusNumerator (pw (succ k) m)) (pw k m) hden
  have rep1 := RationalGaussianEmbedding.embed_from_representation (RationalNonnegativePowers.power (succ k) k m)
    (ZT.ofNat (pw (succ k) m)) (pw k m) (RationalNonnegativePowers.power_represents (succ k) k m hk)
  have heq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (RationalGaussianEmbedding.native (ZT.ofNat (pw (succ k) m)))
      (radiusNumerator (pw (succ k) m)) := by
    apply GaussianRootAlgebra.equal_of_values <;> rfl
  exact canonical_unique _ _ _ (pw k m) hc1 hc2 hden
    (represents_congr (.eqRefl _) heq (.eqRefl _) rep1) (radius_represents _ _ hden)

theorem pw_three_eq (a : PTm n) :
    Γ ⊢[PRAAx] pw a (num 3) ≐ a * a * a := by
  have e3 : Γ ⊢[PRAAx] (num 3 : PTm n) ≐ succ two := by
    apply deriveNat; ipra_simps; ring
  have p0 := natEq (pw_zero (Γ := Γ) a)
  have p1 := natEq (pw_succ (Γ := Γ) a zero)
  have p2 := natEq (pw_succ (Γ := Γ) a one)
  have p3 := natEq ((congrAp2 powF e3 (.eqRefl a)).eqTrans (pw_succ a two))
  apply deriveNat; ipra_simps; rw [p3, p2, p1, p0]; ring

private theorem pw_succ_three_expand (a : PTm n) :
    Γ ⊢[PRAAx] pw (succ a) (num 3) ≐ a * a * a + num 3 * a * a + num 3 * a + one := by
  have p := natEq (pw_three_eq (Γ := Γ) (succ a))
  apply deriveNat; ipra_simps; rw [p]; ring

theorem sharp_ratio_error (k s A₁ B₁ A₂ B₂ p : PTm n)
    (hk : Γ ⊢[PRAAx] le one k)
    (hB₁ : Γ ⊢[PRAAx] le one B₁) (hB₂ : Γ ⊢[PRAAx] le one B₂)
    (hA₁ : Γ ⊢[PRAAx] le A₁ (num 3 * B₁)) (hA₂ : Γ ⊢[PRAAx] le A₂ (num 3 * B₂))
    (hs3 : Γ ⊢[PRAAx] bounded s (num 3) one)
    (hs : Γ ⊢[PRAAx] bounded s A₁ B₁)
    (hs1 : Γ ⊢[PRAAx] bounded (qsub s qone) A₂ B₂) :
    Γ ⊢[PRAAx] distanceBounded (ap2 ratioF p (ratioData k s (num 3))) (firstOrderRatio k s)
      (A₁ * A₂ * (num 3 * k + one) * unit p + num 228 * B₁ * B₂ * pw k (num 3))
      (num 6 * B₁ * B₂ * pw k (num 3) * unit p) := by
  let M := index (num 88) p
  let q_log := GaussianBoundedConstantProductName.clock (inputPrecision (num 88) p) (num 3)
  let u := sample q_log (succ k) k
  let s₃ : PTm n := radiusPoint (num 3) one
  let N_u := uNum q_log k
  let D_u := uDen q_log k
  have hDu : Γ ⊢[PRAAx] le one D_u := uDen_pos q_log k
  have huEq : Γ ⊢[PRAAx] u ≐ radiusPoint N_u D_u := harmonic_sample_radiusPoint q_log k
  have hnp3 : Γ ⊢[PRAAx] naturalPoint (num 3) ≐ s₃ := natural_point_eq_radiusPoint (num 3)
  have h1 := ratio_vs_scalarSum k s p hk hs3
  have hUclose := scalarSum_u_close k p hk
  have hU3close := scalarSum_u3_close k p hk
  have hpow1 := rationalPower_eq_radiusPoint k one hk
  have hpow1R : Γ ⊢[PRAAx] rationalPower (succ k) k one ≐ radiusPoint (succ k) k :=
    hpow1.eqTrans (radius_congr (pw_one (succ k)) (pw_one k))
  have hrp1 : Γ ⊢[PRAAx] qsub (rationalPower (succ k) k one) qone ≐ radiusPoint one k := by
    have h1r := radius_represents (Γ := Γ) one k hk
    have hr1 := radius_represents (Γ := Γ) (succ k) k hk
    have hc1 := ofGaussian_canonical (Γ := Γ) (radiusNumerator (succ k)) k hk
    have hc2 := ofGaussian_canonical (Γ := Γ) (radiusNumerator one) k hk
    have core : Γ ⊢[PRAAx] qsub (radiusPoint (succ k) k) qone ≐ radiusPoint one k := by
      ipra_gauss_eq with [hc1, hc2, h1r, hr1]
    exact (qsub_congr hpow1R (.eqRefl qone)).eqTrans core
  have hpow3 := rationalPower_eq_radiusPoint k (num 3) hk
  have hrp3 : Γ ⊢[PRAAx] qsub (rationalPower (succ k) k (num 3)) (qadd qone (qmul s₃ (radiusPoint one k))) ≐
      radiusPoint (num 3 * k + one) (pw k (num 3)) := by
    have hk3 := power_positive k (num 3) hk
    have h3exp := pw_succ_three_expand (Γ := Γ) k
    have pk3 := pw_three_eq (Γ := Γ) k
    have hk3' : Γ ⊢[PRAAx] le one (k * k * k) := le_congr (.eqRefl one) pk3 hk3
    have hc1 := ofGaussian_canonical (Γ := Γ) (radiusNumerator (k * k * k + num 3 * k * k + num 3 * k + one)) (k * k * k) hk3'
    have hc2 := ofGaussian_canonical (Γ := Γ) (radiusNumerator (num 3 * k + one)) (k * k * k) hk3'
    have r1 := radius_represents (Γ := Γ) (k * k * k + num 3 * k * k + num 3 * k + one) (k * k * k) hk3'
    have r2 := radius_represents (Γ := Γ) (num 3) one (le_refl one)
    have r3 := radius_represents (Γ := Γ) one k hk
    have r4 := radius_represents (Γ := Γ) (num 3 * k + one) (k * k * k) hk3'
    have core : Γ ⊢[PRAAx] qsub (radiusPoint (k * k * k + num 3 * k * k + num 3 * k + one) (k * k * k))
        (qadd qone (qmul s₃ (radiusPoint one k))) ≐ radiusPoint (num 3 * k + one) (k * k * k) := by
      ipra_gauss_eq with [hc1, hc2, r1, r2, r3, r4]
    exact ((qsub_congr (hpow3.eqTrans (radius_congr h3exp pk3)) (.eqRefl _)).eqTrans core).eqTrans
      (radius_congr (.eqRefl _) pk3.eqSymm)
  have hs3_b : Γ ⊢[PRAAx] bounded s₃ (num 3) one := radius_bounded (num 3) one (le_refl one)
  have hsubEq : Γ ⊢[PRAAx] qsub (qsub (scalarSum u M) qone) (qsub (rationalPower (succ k) k one) qone) ≐
      qsub (scalarSum u M) (rationalPower (succ k) k one) := by
    have hcu := GaussianRationalFiniteSum.sum_canonical (Γ := Γ) scalarBody (succ M) u
    have hcp := RationalGaussianEmbedding.embed_canonical (Γ := Γ) (RationalNonnegativePowers.power (succ k) k one)
    ipra_gauss_eq with [hcu, hcp]
  have hsubU : Γ ⊢[PRAAx] distanceBounded (qsub (scalarSum u M) qone) (radiusPoint one k) (num 4) (unit p) :=
    distance_congr (.eqRefl _) hrp1 (.eqRefl _) (.eqRefl _)
      (bound_congr hsubEq.eqSymm (.eqRefl _) (.eqRefl _) hUclose)
  have h3x4 : Γ ⊢[PRAAx] num 3 * num 4 ≐ num 12 := by ipra_ring
  have hTerm2 : Γ ⊢[PRAAx] distanceBounded (qadd qone (qmul s₃ (qsub (scalarSum u M) qone)))
      (qadd qone (qmul s₃ (radiusPoint one k))) (num 12) (unit p) := by
    have hmul := distance_congr (.eqRefl _) (.eqRefl _) h3x4 (.eqRefl _)
      (distance_mul_left_one (unit_positive p) hs3_b hsubU)
    have hcA := qadd_canonical (Γ := Γ) qone (qmul s₃ (qsub (scalarSum u M) qone))
    have hcB := qadd_canonical (Γ := Γ) qone (qmul s₃ (radiusPoint one k))
    have hqm1 := qmul_canonical (Γ := Γ) s₃ (qsub (scalarSum u M) qone)
    have hqm2 := qmul_canonical (Γ := Γ) s₃ (radiusPoint one k)
    have heqSub : Γ ⊢[PRAAx] qsub (qadd qone (qmul s₃ (qsub (scalarSum u M) qone)))
        (qadd qone (qmul s₃ (radiusPoint one k))) ≐
        qsub (qmul s₃ (qsub (scalarSum u M) qone)) (qmul s₃ (radiusPoint one k)) := by
      ipra_gauss_eq with [hcA, hcB, hqm1, hqm2]
    exact bound_congr heqSub.eqSymm (.eqRefl _) (.eqRefl _) hmul
  have hDiffDist : Γ ⊢[PRAAx] distanceBounded
      (qsub (scalarSum (qmul s₃ u) M) (qadd qone (qmul s₃ (qsub (scalarSum u M) qone))))
      (radiusPoint (num 3 * k + one) (pw k (num 3))) (num 16) (unit p) := by
    have h3u_eq : Γ ⊢[PRAAx] scalarSum (natScale (num 3) u) M ≐ scalarSum (qmul s₃ u) M :=
      sum_index_congr scalarBody (.eqRefl _) ((natScale_as_product (num 3) u).eqTrans (qmul_congr hnp3 (.eqRefl u)))
    have hU3' := distance_congr h3u_eq (.eqRefl _) (.eqRefl _) (.eqRefl _) hU3close
    have hcL1 := GaussianRationalFiniteSum.sum_canonical (Γ := Γ) scalarBody (succ M) (qmul s₃ u)
    have hcL2 := qadd_canonical (Γ := Γ) qone (qmul s₃ (qsub (scalarSum u M) qone))
    have hcR1 := RationalGaussianEmbedding.embed_canonical (Γ := Γ) (RationalNonnegativePowers.power (succ k) k (num 3))
    have hcR2 := qadd_canonical (Γ := Γ) qone (qmul s₃ (radiusPoint one k))
    have hdiffB := bounded_sum _ _ (num 4) (unit p) (num 12) (unit p) (unit_positive p) (unit_positive p)
      hU3' (distance_symmetric _ _ _ _ (unit_positive p) hTerm2)
    have hident : Γ ⊢[PRAAx] qadd (qsub (scalarSum (qmul s₃ u) M) (rationalPower (succ k) k (num 3)))
        (qsub (qadd qone (qmul s₃ (radiusPoint one k))) (qadd qone (qmul s₃ (qsub (scalarSum u M) qone)))) ≐
        qsub (qsub (scalarSum (qmul s₃ u) M) (qadd qone (qmul s₃ (qsub (scalarSum u M) qone))))
          (qsub (rationalPower (succ k) k (num 3)) (qadd qone (qmul s₃ (radiusPoint one k)))) := by
      ipra_gauss_eq with [hcL1, hcL2, hcR1, hcR2]
    have h16_raw : Γ ⊢[PRAAx] bounded
        (qadd (qsub (scalarSum (qmul s₃ u) M) (rationalPower (succ k) k (num 3)))
          (qsub (qadd qone (qmul s₃ (radiusPoint one k))) (qadd qone (qmul s₃ (qsub (scalarSum u M) qone)))))
        (num 16) (unit p) :=
      bounded_radius_mono _ _ _ (num 16) (unit p)
        (positive_product _ _ (unit_positive p) (unit_positive p)) (unit_positive p)
        (by ipra_le!) hdiffB
    have h16 : Γ ⊢[PRAAx] distanceBounded
        (qsub (scalarSum (qmul s₃ u) M) (qadd qone (qmul s₃ (qsub (scalarSum u M) qone))))
        (qsub (rationalPower (succ k) k (num 3)) (qadd qone (qmul s₃ (radiusPoint one k))))
        (num 16) (unit p) :=
      bound_congr hident (.eqRefl _) (.eqRefl _) h16_raw
    exact distance_congr (.eqRefl _) hrp3 (.eqRefl _) (.eqRefl _) h16
  have hMaj6Eq : Γ ⊢[PRAAx]
      qsub (scalarSum (qmul s₃ u) M) (qadd qone (qmul s₃ (qsub (scalarSum u M) qone))) ≐
        radiusPoint (num 6 * majNum N_u D_u M) (majDen N_u D_u M) := by
    have hf := scalarSum_factor_diff (Γ := Γ) s₃ u M
    have hd := diffSum_at_three_eq N_u D_u M hDu
    have hdiffC : Γ ⊢[PRAAx] diffSum s₃ u M ≐ diffSum s₃ (radiusPoint N_u D_u) M :=
      sum_index_congr diffBody (.eqRefl M) (congrPairT (.eqRefl s₃) huEq)
    have hs6 : Γ ⊢[PRAAx] qmul s₃ (qsub s₃ qone) ≐ radiusPoint (num 6) one := by
      have hc1 := qmul_canonical (Γ := Γ) s₃ (qsub s₃ qone)
      have hc2 := ofGaussian_canonical (Γ := Γ) (radiusNumerator (num 6)) one (le_refl one)
      have r3 := radius_represents (Γ := Γ) (num 3) one (le_refl one)
      have r6 := radius_represents (Γ := Γ) (num 6) one (le_refl one)
      ipra_gauss_eq with [hc1, hc2, r3, r6]
    have hmul := (qmul_congr hs6 (hdiffC.eqTrans hd)).eqTrans
      (radius_multiply (num 6) one (majNum N_u D_u M) (majDen N_u D_u M) (le_refl one) (majDen_pos N_u D_u M hDu))
    exact hf.eqTrans (hmul.eqTrans (radius_congr (.eqRefl _) (one_mul _)))
  have hMaj6Bd : Γ ⊢[PRAAx] bounded (radiusPoint (num 6 * majNum N_u D_u M) (majDen N_u D_u M))
      ((num 3 * k + one) * unit p + num 16 * pw k (num 3)) (pw k (num 3) * unit p) := by
    have hk3 := power_positive k (num 3) hk
    have hDiffScaled := distance_congr hMaj6Eq (.eqRefl _) (.eqRefl _) (.eqRefl _) hDiffDist
    have hDist := distance_radius_scale (unit_positive p) hk3 hDiffScaled
    have hBase := radius_bounded (num 3 * k + one) (pw k (num 3)) hk3
    have hBaseScaled : Γ ⊢[PRAAx] bounded (radiusPoint (num 3 * k + one) (pw k (num 3)))
        ((num 3 * k + one) * unit p) (unit p * pw k (num 3)) :=
      bounded_radius_mono _ _ _ _ _ hk3 (positive_product _ _ (unit_positive p) hk3)
        (by ipra_le!) hBase
    have hB := norm_from_distance_same (positive_product _ _ (unit_positive p) hk3)
      (distance_congr (.eqRefl _) (.eqRefl _) (mul_comm _ _) (.eqRefl _) hDist) hBaseScaled
    exact bound_congr (.eqRefl _) (by ipra_ring) (mul_comm _ _) hB
  have hMajCleared := bounded_to_cleared _ (radiusNumerator (num 6 * majNum N_u D_u M)) (majDen N_u D_u M) _ _
    (majDen_pos N_u D_u M hDu) (positive_product _ _ (power_positive k (num 3) hk) (unit_positive p))
    (radius_represents _ _ (majDen_pos N_u D_u M hDu)) hMaj6Bd
  have hMajSq : Γ ⊢[PRAAx]
      le (((pw k (num 3) * unit p) * (num 6 * majNum N_u D_u M)) * ((pw k (num 3) * unit p) * (num 6 * majNum N_u D_u M)))
        ((((num 3 * k + one) * unit p + num 16 * pw k (num 3)) * majDen N_u D_u M) *
          (((num 3 * k + one) * unit p + num 16 * pw k (num 3)) * majDen N_u D_u M)) := by
    have hn := natEq (GaussianDominantPairAlgebra.radius_numerator_norm (Γ := Γ) (num 6 * majNum N_u D_u M))
    exact le_congr (by apply deriveNat; ipra_simps; rw [hn]; ring) (by ipra_ring) hMajCleared
  have hMajIneq := nat_sqrt_mono hMajSq
  have hDiffBdRaw := diffSum_bounded s N_u D_u M hDu hs3
  have hDiffBd : Γ ⊢[PRAAx] bounded (diffSum s u M)
      ((num 3 * k + one) * unit p + num 16 * pw k (num 3)) (num 6 * pw k (num 3) * unit p) := by
    have hDiffBd' := bound_congr (sum_index_congr diffBody (.eqRefl M) (congrPairT (.eqRefl s) huEq)).eqSymm
      (.eqRefl _) (.eqRefl _) hDiffBdRaw
    exact bounded_radius_mono _ _ _ _ _ (majDen_pos N_u D_u M hDu)
      (positive_product _ _ (positive_product (num 6) _ (Common.one_le_succ (num 5)) (power_positive k (num 3) hk))
        (unit_positive p))
      (le_congr (by ipra_ring) (.eqRefl _) hMajIneq) hDiffBd'
  have hProdBd : Γ ⊢[PRAAx]
      distanceBounded (scalarSum (qmul s u) M) (qadd qone (qmul s (qsub (scalarSum u M) qone)))
        (A₁ * A₂ * ((num 3 * k + one) * unit p + num 16 * pw k (num 3)))
        (num 6 * B₁ * B₂ * pw k (num 3) * unit p) := by
    have hss1 := bounded_product s (qsub s qone) A₁ B₁ A₂ B₂ hB₁ hB₂ hs hs1
    have hdenD : Γ ⊢[PRAAx] le one (num 6 * pw k (num 3) * unit p) :=
      positive_product _ _ (positive_product (num 6) _ (Common.one_le_succ (num 5)) (power_positive k (num 3) hk))
        (unit_positive p)
    have hmain := bounded_product _ _ _ (B₁ * B₂) _ _ (positive_product _ _ hB₁ hB₂) hdenD hss1 hDiffBd
    exact bound_congr (scalarSum_factor_diff s u M).eqSymm (.eqRefl _) (by ipra_ring) hmain
  have h2 : Γ ⊢[PRAAx]
      distanceBounded (qadd qone (qmul s (qsub (scalarSum u M) qone))) (firstOrderRatio k s)
        (num 12) (unit p) := by
    have hmul := distance_congr (.eqRefl _) (.eqRefl _) h3x4 (.eqRefl _)
      (distance_mul_left_one (unit_positive p) hs3 hsubU)
    have hcA := qadd_canonical (Γ := Γ) qone (qmul s (qsub (scalarSum u M) qone))
    have hcB := qadd_canonical (Γ := Γ) qone (qmul s (radiusPoint one k))
    have hqm1 := qmul_canonical (Γ := Γ) s (qsub (scalarSum u M) qone)
    have hqm2 := qmul_canonical (Γ := Γ) s (radiusPoint one k)
    have heqSub : Γ ⊢[PRAAx] qsub (qadd qone (qmul s (qsub (scalarSum u M) qone)))
        (qadd qone (qmul s (radiusPoint one k))) ≐
        qsub (qmul s (qsub (scalarSum u M) qone)) (qmul s (radiusPoint one k)) := by
      ipra_gauss_eq with [hcA, hcB, hqm1, hqm2]
    have hfo : Γ ⊢[PRAAx] qadd qone (qmul s (radiusPoint one k)) ≐ firstOrderRatio k s :=
      qadd_congr (.eqRefl qone) (qmul_commutative s (radiusPoint one k))
    exact distance_congr (.eqRefl _) hfo (.eqRefl _) (.eqRefl _)
      (bound_congr heqSub.eqSymm (.eqRefl _) (.eqRefl _) hmul)
  have hC : Γ ⊢[PRAAx] le one (num 6 * B₁ * B₂ * pw k (num 3) * unit p) :=
    positive_product _ _
      (positive_product _ _
        (positive_product _ B₂
          (positive_product (num 6) B₁ (Common.one_le_succ (num 5)) hB₁)
          hB₂)
        (power_positive k (num 3) hk))
      (unit_positive p)
  have h1Scaled : Γ ⊢[PRAAx] distanceBounded (ap2 ratioF p (ratioData k s (num 3))) (scalarSum (qmul s u) M)
      (num 12 * B₁ * B₂ * pw k (num 3)) (num 6 * B₁ * B₂ * pw k (num 3) * unit p) :=
    distance_radius_mono _ _ two (unit p) _ _ (unit_positive p) hC (by ipra_le!) h1
  have h2Scaled : Γ ⊢[PRAAx] distanceBounded (qadd qone (qmul s (qsub (scalarSum u M) qone))) (firstOrderRatio k s)
      (num 72 * B₁ * B₂ * pw k (num 3)) (num 6 * B₁ * B₂ * pw k (num 3) * unit p) :=
    distance_radius_mono _ _ (num 12) (unit p) _ _ (unit_positive p) hC (by ipra_le!) h2
  have hChain := distance_triangle_same _ _ _ _ _ _ hC
    (distance_triangle_same _ _ _ _ _ _ hC h1Scaled hProdBd) h2Scaled
  refine distance_radius_mono_same hC ?_ hChain
  have hAprod : Γ ⊢[PRAAx] le (A₁ * A₂) (num 9 * (B₁ * B₂)) :=
    le_congr (.eqRefl _) (by ipra_ring) (AnalyticNumberTheory.PhiLower.le_mul_mono hA₁ hA₂)
  ipra_le 16 * sl hAprod * sl (zero_le (pw k (num 3)))

#print axioms geoSum_mul_sub
#print axioms scalarSum_factor_diff
#print axioms diffSum_bounded
#print axioms sharp_ratio_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
