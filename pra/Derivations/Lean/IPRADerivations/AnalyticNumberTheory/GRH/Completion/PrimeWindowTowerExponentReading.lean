import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTailAbsorption
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTransferRounding
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedHarmonicCommonScale

/-!
# The sampled exponent of a real factor and the sampled logarithm

`PrimeWindowTowerTailAbsorption.tailExponent v t δ b` is the rational sample of `-(δ/b)·log t` that
the named exponential evaluates. `ComplexPhase.logSample c t` is the harmonic-mesh sample
`H_{Q·t} - H_Q`, `Q = mesh c = 4·2^c`, of `log t`.

## The exponent

* `exponentStage v t δ b`: the stage of the logarithm that enters the exponent;
  `exponent_stage_lower`: it is at least `v`.
* `tail_exponent_reading`: the exact identity
  `tailExponent v t δ b = -(logSample c t · (δ/b))` with `c = exponentStage v t δ b`. The two
  recodings of the product name do not change the value, so there is no error term;
  `tail_exponent_enclosure` is the same statement as a distance with the radius `0`.

## The sampled logarithm as a fraction of natural numbers

With `Q = mesh c` and `F = logBottom c t = (Q·t)!`:

* `logTop c t = F·H_{Q·t} - F·H_Q`, and `log_reading`: `logSample c t = logTop c t / logBottom c t`
  for `t ≥ 1`;
* `log_scale`: the same numerator over the denominator `(Q·J)!` of a larger horizon `J ≥ t`;
* `log_top_le`: `log t ≤ B` for `t ≤ 2^B`;
* `log_monotone`: `log t ≤ log t'` for `1 ≤ t ≤ t'`, at the same stage;
* `log_window_lower`: `log t ≥ log L + W/2` for `t ≥ 2^W·L`, at the same stage;
* `log_restage`: the samples of `log t` at two arbitrary stages differ by at most `2`.

All of them are inequalities between natural numbers, with cleared denominators.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerExponentReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.Probability.Variance (ad ad_sq)
open Products (fact)
open ComplexLogarithmRemainder (eval_im_code eval_re_code normSq normSq_eval)
open ComplexPhase (logSample)
open GammaEulerConstantName (mesh mesh_positive)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_represents represents_cross)
open GaussianGammaFiniteApproximantName (logF log_regular log_sample_at)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul qmul_canonical represents_congr)
open GaussianRationalMetric (bounded_to_cleared distanceBounded qnegative qnegative_canonical)
open GaussianRootAlgebra (equal_of_values equal_re im_add im_mul im_neg im_scale re_add re_mul
  re_neg re_scale)
open QuarticTaylorCoefficientProgram (negativeLog)
open RawCharacterHarmonicExponentialReading (exponent_at meshClock)
open RawCharacterNamedRationalPower (weightCoordinate)
open RetainedHarmonicCommonScale (commonLogNumerator log_at_common_scale)
open PrimeWindowTowerKernelCircleAlgebra (Rep)
open PrimeWindowTowerTailAbsorption (tailExponent)
open PrimeWindowTowerTransferRounding (coordinate_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The exponent -/

/-- The stage of the logarithm sample in `tailExponent v t δ b`. -/
def exponentStage (v t δ b : PTm n) : PTm n := meshClock v t (weightCoordinate δ b)

/-- The stage of the logarithm is at least the precision of the exponential. -/
theorem exponent_stage_lower (v t δ b : PTm n) : Γ ⊢[PRAAx] le v (exponentStage v t δ b) :=
  le_trans (le_add_right _ _) (le_trans (le_add_right _ _)
    (le_trans (le_add_right _ _) (le_add_right _ _)))

private theorem negative_product (x z : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul (GaussianRationalHorner.ofGaussian
        (ComplexLogarithmRemainder.code ⟨zero,one⟩ (ZT.ofNat zero)) one) x) z ≐
      qnegative (qmul x z) := by
  let m : Rep Γ := ⟨_, ComplexLogarithmRemainder.code ⟨zero,one⟩ (ZT.ofNat zero), one, le_refl one,
    GaussianRationalHorner.ofGaussian_represents _ _ (le_refl one)⟩
  let L : Rep Γ := (m.times (Rep.raw x)).times (Rep.raw z)
  let R : Rep Γ := ((Rep.raw x).times (Rep.raw z)).minus
  apply Rep.equal L R (qmul_canonical _ _) (qnegative_canonical _)
  apply equal_of_values <;>
    simp only [L, R, m, Rep.raw, Rep.times, Rep.minus, re_mul, im_mul, re_scale, im_scale, re_neg,
      im_neg, eval_re_code, eval_im_code, ZT.toZ_ofNat] <;>
    simp only [ZT.toZ] <;> ipra_simps <;> ring

/-- **The sampled exponent is minus the sampled logarithm times the displacement.** -/
theorem tail_exponent_reading (v t δ b : PTm n) :
    Γ ⊢[PRAAx] tailExponent v t δ b ≐
      qnegative (qmul (logSample (exponentStage v t δ b) t) (radiusPoint δ b)) :=
  (exponent_at _ t (weightCoordinate δ b)).eqTrans (negative_product _ _)

/-- The reading of the sampled exponent as a distance, with the radius `0/2^r`. -/
theorem tail_exponent_enclosure (v t δ b r : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (tailExponent v t δ b)
      (qnegative (qmul (logSample (exponentStage v t δ b) t) (radiusPoint δ b))) zero (unit r) :=
  distance_congr (.eqRefl _) (tail_exponent_reading v t δ b) (.eqRefl _) (.eqRefl _)
    (GaussianRationalPowerDifference.distance_refl_zero _ _ (unit_positive r))

/-! ## Fractions -/

/-- Equal fractions have equal cross products. -/
theorem fraction_cross (A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] radiusPoint A B ≐ radiusPoint C D) : Γ ⊢[PRAAx] A*D ≐ C*B := by
  have e := equal_re (represents_cross (radiusPoint C D) (radiusNumerator A) (radiusNumerator C) B D
    (represents_congr h (GaussianRootAlgebra.equal_refl _) (.eqRefl _) (radius_represents A B hB))
    (radius_represents C D hD))
  simp only [re_scale, radiusNumerator, eval_re_code, ZT.toZ_ofNat] at e
  apply deriveNat
  ipra_simps
  linear_combination e

/-- **The distance of two fractions as an inequality.** `|A/B - C/D| ≤ E/G` gives
`A/B ≤ C/D + E/G`. -/
theorem fraction_distance (A B C D E G : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hD : Γ ⊢[PRAAx] le one D) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint A B) (radiusPoint C D) E G) :
    Γ ⊢[PRAAx] le (G*(A*D)) (G*(C*B)+E*(B*D)) := by
  let Df : Rep Γ := (Rep.fraction A B hB).plus (Rep.fraction C D hD).minus
  have cleared := bounded_to_cleared _ Df.a Df.E E G Df.pos hG Df.rep h
  have hn : Groth.ι (Q.mk Γ (normSq Df.a)) =
      (Groth.ι (Q.mk Γ A)*Groth.ι (Q.mk Γ D)-Groth.ι (Q.mk Γ C)*Groth.ι (Q.mk Γ B))^2 := by
    rw [normSq_eval]
    simp only [Df, Rep.plus, Rep.minus, Rep.fraction, radiusNumerator, re_add, im_add, re_scale,
      im_scale, re_neg, im_neg, eval_re_code, eval_im_code, ZT.toZ_ofNat]
    ipra_simps
    ring
  have hE : Groth.ι (Q.mk Γ Df.E) = Groth.ι (Q.mk Γ B)*Groth.ι (Q.mk Γ D) := by
    change Groth.ι (Q.mk Γ (B*D)) = _
    ipra_simps
  refine coordinate_upper (G*(A*D)) (G*(C*B)) zero (E*(B*D)) ?_
  ipra_le sl cleared
    using (have s := natEq (ad_sq (Γ := Γ) (G*(A*D)) (G*(C*B)))
           rw [hn, hE]
           try ipra_simps
           try simp only [Q.mk_mul, map_mul] at s
           linear_combination -s)

/-! ## The sampled logarithm as a fraction -/

/-- The denominator `(Q·t)!` of the sample of `log t`, `Q = mesh c`. -/
def logBottom (c t : PTm n) : PTm n := fact (mesh c*t)

/-- The numerator of the sample `H_{Q·t} - H_Q` of `log t` over `(Q·t)!`, `Q = mesh c`. -/
def logTop (c t : PTm n) : PTm n := commonLogNumerator (mesh c) t t

ipra_subst logBottom [fact]
ipra_subst logTop

theorem log_bottom_positive (c t : PTm n) : Γ ⊢[PRAAx] le one (logBottom c t) :=
  factorial_positive _

/-- **The sampled logarithm as a fraction.** -/
theorem log_reading (c t : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] logSample c t ≐ radiusPoint (logTop c t) (logBottom c t) :=
  log_at_common_scale c t t ht (le_refl t)

/-- The sampled logarithm over the denominator of a larger horizon. -/
theorem log_scale (c t J : PTm n) (ht : Γ ⊢[PRAAx] le one t) (hJ : Γ ⊢[PRAAx] le t J) :
    Γ ⊢[PRAAx] logTop c t*fact (mesh c*J) ≐ commonLogNumerator (mesh c) J t*logBottom c t :=
  fraction_cross _ _ _ _ (log_bottom_positive c t) (factorial_positive _)
    ((log_reading c t ht).eqSymm.eqTrans (log_at_common_scale c t J ht hJ))

/-- **The sampled logarithm of a number up to `2^B` is at most `B`.** -/
theorem log_top_le (c t B : PTm n) (hB : Γ ⊢[PRAAx] le t (pw two B)) :
    Γ ⊢[PRAAx] le (logTop c t) (B*logBottom c t) :=
  Order.monus_le_of_le_add
    (le_congr (.eqRefl _) (.eqRefl _)
      (RationalHarmonicDyadicUpper.offset_upper (mesh c) t B (logBottom c t) (mesh_positive c) hB))

/-- **The sampled logarithm is monotone, at a fixed stage.** -/
theorem log_monotone (c t t' : PTm n) (ht : Γ ⊢[PRAAx] le one t) (h : Γ ⊢[PRAAx] le t t') :
    Γ ⊢[PRAAx] le (logTop c t*logBottom c t') (logTop c t'*logBottom c t) :=
  le_congr (log_scale c t t' ht h).eqSymm (.eqRefl _)
    (mul_le_mul_right (logBottom c t)
      (harmonic_log_numerator_mono (M := mesh c) (F := fact (mesh c*t')) h))

/-- **The sampled logarithm across a dyadic window.** For `t ≥ 2^W·L`:
`log t ≥ log L + W/2`, at a fixed stage. -/
theorem log_window_lower (c t L W : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] le (pw two W*L) t) :
    Γ ⊢[PRAAx] le (two*(logTop c L*logBottom c t)+W*(logBottom c L*logBottom c t))
      (two*(logTop c t*logBottom c L)) := by
  let Q := mesh c
  let F := fact (Q*t)
  let a := harmonicLogNumerator Q (pw two W) F
  let l := harmonicLogNumerator Q L F
  let u := harmonicLogNumerator Q (num 2) F
  have hQ := mesh_positive (Γ := Γ) c
  have hp : Γ ⊢[PRAAx] le one (pw two W) := pw_one_le Common.one_le_two W
  have hpt : Γ ⊢[PRAAx] le (pw two W) t :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (pw two W) hL)) h
  have hLt : Γ ⊢[PRAAx] le L t :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right L hp)) h
  have product := (harmonic_log_numerator_mul_bounds hQ hp hL (mul_le_mul_left Q h)).andE₁
  have mono : Γ ⊢[PRAAx] le (harmonicLogNumerator Q (pw two W*L) F) (logTop c t) :=
    harmonic_log_numerator_mono h
  have scale : Γ ⊢[PRAAx] logTop c L*F ≐ l*logBottom c L := log_scale c L t hL hLt
  have key : Γ ⊢[PRAAx] le (two*l+W*F) (two*logTop c t) := by
    refine .orE (lt_or_le zero W) ?_ ?_
    · have hW : (lt zero W::Γ) ⊢[PRAAx] le one W := Prf.hyp0
      have two_le : (lt zero W::Γ) ⊢[PRAAx] le (num 2) (pw two W) :=
        le_congr (pw_one _) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hW)
      have powers := (harmonic_log_numerator_pow_bounds (Γ := lt zero W::Γ) (x := num 2) (D := W)
        hQ.wk Common.one_le_two (mul_le_mul_left Q hpt.wk)).andE₁
      have half := (harmonic_dyadic_unit_bounds hQ.wk
        (mul_le_mul_left Q (le_trans two_le hpt.wk))).andE₁
      have powers' : (lt zero W::Γ) ⊢[PRAAx] le (W*u) a := powers
      have half' : (lt zero W::Γ) ⊢[PRAAx] le F (num 2*u) := half
      have product' : (lt zero W::Γ) ⊢[PRAAx] le (a+l) (harmonicLogNumerator Q (pw two W*L) F) :=
        product.wk
      ipra_le 2*sl mono.wk+2*sl product'+2*sl powers'+𝔞 W*sl half'
    · have product' : (le W zero::Γ) ⊢[PRAAx] le (a+l) (harmonicLogNumerator Q (pw two W*L) F) :=
        product.wk
      have hW : (le W zero::Γ) ⊢[PRAAx] le W zero := Prf.hyp0
      ipra_le 2*sl mono.wk+2*sl product'+2*𝔞 a+sl hW*𝔞 F
  have e := natEq scale
  change Γ ⊢[PRAAx] le (two*(logTop c L*F)+W*(logBottom c L*F)) (two*(logTop c t*logBottom c L))
  ipra_le 𝔞 (logBottom c L)*sl key with 2*e

/-- **The samples of one logarithm at two stages differ by at most two.** -/
theorem log_restage (c c' t : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] le (logTop c t*logBottom c' t)
      (logTop c' t*logBottom c t+two*(logBottom c t*logBottom c' t)) := by
  let U := unit c
  let U' := unit c'
  have hU := unit_positive (Γ := Γ) c
  have hU' := unit_positive (Γ := Γ) c'
  have near : Γ ⊢[PRAAx] distanceBounded (radiusPoint (logTop c t) (logBottom c t))
      (radiusPoint (logTop c' t) (logBottom c' t)) (U+U') (U*U') :=
    distance_congr ((log_sample_at c t).eqTrans (log_reading c t ht))
      ((log_sample_at c' t).eqTrans (log_reading c' t ht)) (.eqRefl _) (.eqRefl _)
      (GaussianNameEquivalence.point_at logF t c c' (log_regular t ht))
  have hG := positive_product _ _ hU hU'
  have raw := fraction_distance _ _ _ _ _ _ (log_bottom_positive c t) (log_bottom_positive c' t) hG
    near
  apply Common.mul_cancel_le hG
  ipra_le sl raw+𝔞 (logBottom c t)*𝔞 (logBottom c' t)*(𝔞 U*sl hU'+𝔞 U'*sl hU)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerExponentReading
