import IPRADerivations.Analysis.Exponential.Names.Phases.ComplexPhaseMagnitude
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicDyadicUpper
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianExactDiskExponential
import IPRADerivations.Analysis.Gamma.EulerProducts.Exponents.Folded.GaussianGammaFoldedApproximantBalance
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.Names.Rates.Perturbations.GaussianNamedUnitPrefactorTransport
import IPRADerivations.Analysis.Gamma.FunctionalEquations.Multiplication.PowerEstimates.GaussianGaussMultiplicationLogarithm

/-!
# Variation of the complex Dirichlet phase at neighboring integers

A common harmonic-logarithm clock gives the leading `1/N` estimate.
The checked exponential addition law and the small-exponent estimate
then give a uniform adjacent-index bound on the actual phase samples.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseVariation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaFiniteApproximantName (logF log_regular log_sample_at)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_triangle_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open ComplexPhase (logClock coefficient exponentF exponentData data sample source)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianNameArithmetic (multiplyF multiplyData)

variable {n : Nat} {Γ : List (Fm PTm n)}

section HarmonicLog

open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open GammaMeshRobinLogBridge (harmonicLog harmonicNumerator)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalMetric (bounded_of_same_denominator)
open GaussianRationalPolynomialExponential (factorial_positive)
open RationalGaussianEmbedding (embed embed_from_representation)
open RationalIntegerNormalization (normalize_preserves_value)
open Products (fact)

/-- The exact normalized harmonic difference is at most t if its argument
is at most 2^t. The bound is uniform in every positive mesh Q. -/
theorem harmonic_log_bounded (N Q t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) (hNt : Γ ⊢[PRAAx] le N (pw two t)) :
    Γ ⊢[PRAAx] bounded (embed (harmonicLog N Q)) t one := by
  let U := Q*N
  let F := fact U
  let d := monus (S U F) (S Q F)
  have hU : Γ ⊢[PRAAx] le Q U :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN)
  have sn : Γ ⊢[PRAAx] S U F ≐ S Q F+d := eq_add_of_le (S_mono F hU)
  have full := RationalHarmonicDyadicUpper.offset_upper Q N t F hQ hNt
  have cap : Γ ⊢[PRAAx] le d (t*F) := Order.monus_le_of_le_add full
  have signed : Γ ⊢[PRAAx] ZT.eq (harmonicNumerator N Q) (ZT.ofNat d) :=
    (add_zero (S U F)).eqTrans (sn.eqTrans (add_comm _ _))
  have hF := factorial_positive (Γ := Γ) U
  have rep := embed_from_representation (harmonicLog N Q) (ZT.ofNat d) F
    (scalar_congr (.eqRefl _) signed (.eqRefl _) (normalize_preserves_value _ _ hF))
  have near := bounded_of_same_denominator hF rep
    (le_congr (GaussianDominantPairAlgebra.radius_numerator_norm d).eqSymm (.eqRefl _) (le_refl (d*d)))
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hF (le_refl one)
    (le_congr (Common.mul_one_right d).eqSymm (.eqRefl _) cap) near

/-- A logarithm cap for the original literal mesh sampler at every clock. -/
theorem log_sample_bounded (p N t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hNt : Γ ⊢[PRAAx] le N (pw two t)) : Γ ⊢[PRAAx]
    bounded (ComplexPhase.logSample p N) t one :=
  harmonic_log_bounded N (GammaEulerConstantName.mesh p) t hN (GammaEulerConstantName.mesh_positive p) hNt

end HarmonicLog

/-- At a common clock the original integer logarithms differ by at
most the length of the interval divided by its left endpoint. -/
theorem log_interval (N M p : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] distanceBounded (ap2 logF p M) (ap2 logF p N) (monus M N) N :=
  GaussianGaussMultiplicationLogarithm.integer_log_distance_at N M p (monus M N) N hN hNM hN
    (le_congr (.eqRefl _) (mul_comm _ _) (le_refl _))

/-- The original one-step bound follows from the common-clock interval. -/
theorem log_adjacent (N p : PTm n) (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx]
    distanceBounded (ap2 logF p (succ N)) (ap2 logF p N) one N :=
  distance_congr (.eqRefl _) (.eqRefl _) (Common.monus_of_eq (succ_eq_add_one N))
    (.eqRefl _) (log_interval N (succ N) p hN (le_succ_self N))

private theorem log_distance (N p s t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hs : Γ ⊢[PRAAx] le p s) (ht : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (ap2 logF s N) (ap2 logF t N) two (unit p) :=
  GaussianRationalDistanceOrder.distance_two_errors _ _ _ _ _ (unit_positive s) (unit_positive t) (unit_positive p)
    (GaussianExponentialReference.unit_monotone hs) (GaussianExponentialReference.unit_monotone ht)
    (GaussianNameEquivalence.point_at logF N s t (log_regular N hN))

/-- Two harmonic-mesh samples at any clocks at least p differ by at most two units at p. -/
theorem log_sample_distance (N p s t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hs : Γ ⊢[PRAAx] le p s) (ht : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (ComplexPhase.logSample s N) (ComplexPhase.logSample t N) two (unit p) :=
  distance_congr (log_sample_at s N) (log_sample_at t N) (.eqRefl _) (.eqRefl _)
    (log_distance N p s t hN hs ht)

private theorem log_clock_regular (N M p tpos tneg den : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (ap2 logF (logClock p M tpos tneg den) N)
      (ap2 logF (logClock p N tpos tneg den) N) two (unit p) :=
  log_distance N p _ _ hN (le_add_right _ _) (le_add_right _ _)

/-- Read an exponent query as the product of the literal log and coefficient. -/
theorem exponent_query (p N tpos tneg den : PTm n) : Γ ⊢[PRAAx]
    ap2 exponentF p (exponentData N tpos tneg den) ≐
      qmul (ap2 logF (logClock p N tpos tneg den) N) (coefficient tpos tneg den) :=
  (ComplexPhaseMagnitude.exponent_product p N tpos tneg den).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (log_sample_at _ _).eqSymm (.eqRefl _))

/-- The original fractional ordinate multiplies the interval bound, with
a separate allowance for the two actual internal logarithm clocks. -/
theorem exponent_interval (p N M tpos tneg den R T : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R T) :
    Γ ⊢[PRAAx] distanceBounded (ap2 exponentF p (exponentData M tpos tneg den))
      (ap2 exponentF p (exponentData N tpos tneg den))
      (R*(monus M N*unit p+two*N)) (T*(N*unit p)) :=
  distance_congr
    ((exponent_query p M tpos tneg den).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _)).eqSymm
    ((exponent_query p N tpos tneg den).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _)).eqSymm
    (.eqRefl _) (.eqRefl _)
    (GaussianRationalRoundedPower.distance_mul_left hT (positive_product _ _ hN (unit_positive p)) hR
      (GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hN (unit_positive p)
        (log_interval N M (logClock p M tpos tneg den) hN hNM) (log_clock_regular N M p tpos tneg den hN)))

/-- For adjacent bases, the compiled exponents have leading variation
R/N with at most two internal logarithm rounding units. -/
theorem exponent_adjacent (p N tpos tneg den R : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one) : Γ ⊢[PRAAx]
    distanceBounded (ap2 exponentF p (exponentData (succ N) tpos tneg den))
      (ap2 exponentF p (exponentData N tpos tneg den)) (R*unit p+two*R*N)
      (N*unit p) :=
  distance_congr (.eqRefl _) (.eqRefl _)
    (show Γ ⊢[PRAAx] R*(monus (succ N) N*unit p+two*N) ≐ R*unit p+two*R*N by
      ipra_rw [Common.monus_of_eq (succ_eq_add_one N)]
      ipra_ring) (one_mul _)
    (exponent_interval p N (succ N) tpos tneg den R one hN (le_succ_self _) (le_refl _) hR)

abbrev exponentDifferenceF := GaussianNamedDifference.nameF exponentF exponentF

def exponentDifferenceData (N tpos tneg den M spos sneg sden : PTm n) : PTm n :=
  GaussianNamedDifference.data (exponentData N tpos tneg den) (exponentData M spos sneg sden)

ipra_subst exponentDifferenceData [GaussianNamedDifference.subst_data, ComplexPhase.subst_exponentData]

private abbrev differenceData (N tpos tneg den : PTm n) :=
  exponentDifferenceData (succ N) tpos tneg den N tpos tneg den

/-- The literal difference program adds six units of internal precision error. -/
theorem exponentDifference_bound (p N tpos tneg den M spos sneg sden A B C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hB : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] distanceBounded (ap2 exponentF p (exponentData N tpos tneg den))
      (ap2 exponentF p (exponentData M spos sneg sden)) (A*unit p+C*B) (B*unit p)) :
    Γ ⊢[PRAAx] bounded (ap2 exponentDifferenceF p (exponentDifferenceData N tpos tneg den M spos sneg sden))
      (A*unit p+(C+num 6)*B) (B*unit p) := by
  have hD : Γ ⊢[PRAAx] le one (B*unit p) := positive_product _ _ hB (unit_positive p)
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ hD).iffMp
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hD
        (distance_radius_mono _ _ _ _ (num 6*B) (B*unit p) (unit_positive p) hD
          (le_of_eq_add (d := zero) (by ipra_ring))
          (GaussianNamedDifference.sample_error exponentF exponentF _ _ p
            (ComplexPhase.exponent_regular N tpos tneg den hN) (ComplexPhase.exponent_regular M spos sneg sden hM)))
        ((GaussianReconstructionRoots.distance_zero_iff _ _ _ hD).iffMpr hd)))

private theorem difference_bound (p N tpos tneg den R : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one) : Γ ⊢[PRAAx]
    bounded (ap2 exponentDifferenceF p (differenceData N tpos tneg den))
      (R*unit p+(two*R+num 6)*N) (N*unit p) :=
  exponentDifference_bound p (succ N) tpos tneg den N tpos tneg den R N (two*R)
    (le_trans hN (le_succ_self N)) hN hN (exponent_adjacent p N tpos tneg den R hN hR)

private theorem difference_envelope (N tpos tneg den R : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one) : Γ ⊢[PRAAx]
    GaussianFastValueCut.rawEnvelope exponentDifferenceF (differenceData N tpos tneg den) R N (two*R+num 6) := by
  ipra_enter with [hN, hR] using [differenceData, subst_exponentDifferenceData,
    ComplexPhase.subst_coefficient, GaussianRationalMetric.subst_bounded, two, one]
  exact difference_bound (var 0) (Syn.shift N) (Syn.shift tpos) (Syn.shift tneg)
    (Syn.shift den) (Syn.shift R) hN hR

theorem prefactor_samples (N tpos tneg den : PTm n) (h : Γ ⊢[PRAAx] source N den) : Γ ⊢[PRAAx]
    GaussianNamedUnitPrefactorTransport.unitPrefactorSamples ComplexPhase.nameF (data N tpos tneg den) := by
  ipra_enter with [h] using [ComplexPhase.subst_data, ComplexPhase.subst_source]
  exact .andI (ComplexPhase.sample_canonical (var 0) (Syn.shift N) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den))
    (ComplexPhaseMagnitude.sample_bound (var 0) (Syn.shift N) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den) h)

/-- The two exact phase names differ by multiplication by the exponential
of the shrunk difference of their literal exponents. -/
theorem phase_product_of_difference (N tpos tneg den M spos sneg sden A B C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] source M sden) (hB : Γ ⊢[PRAAx] le one B)
    (hAB : Γ ⊢[PRAAx] le A B)
    (he : Γ ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF
      (exponentDifferenceData N tpos tneg den M spos sneg sden) A B C) :
    let H := ComplexPhase.nameF
    let E := GaussianUnitDiskExponentialName.nameF (GaussianExactDiskShrinking.nameF exponentDifferenceF)
    let u := GaussianExactDiskShrinking.data (exponentDifferenceData N tpos tneg den M spos sneg sden) A B C
    Γ ⊢[PRAAx] crossEquivalent H (multiplyF H E) (data N tpos tneg den)
      (multiplyData H E (data M spos sneg sden) u) := by
  let x := exponentData N tpos tneg den; let y := exponentData M spos sneg sden
  let d := exponentDifferenceData N tpos tneg den M spos sneg sden
  have hx := ComplexPhase.exponent_input N tpos tneg den hN
  have hy := ComplexPhase.exponent_input M spos sneg sden hM.andE₁
  have hd := GaussianNamedDifference.name_regular exponentF exponentF x y hx.andE₁ hy.andE₁
  have hin := GaussianGammaFiniteApproximantName.exponential_input exponentDifferenceF d hd
  have hH := ComplexPhase.name_regular M spos sneg sden hM.andE₁
  exact cross_trans _ _ _ _ _ _
    (cross_symm _ _ _ _ (GaussianGammaFoldedApproximantBalance.exponential_product_equivalent
      exponentF exponentDifferenceF exponentF _ _ _ y d x hy hin hx
      (cross_trans _ _ _ _ _ _ (GaussianNameRingLaws.add_commutative exponentF exponentDifferenceF y d hy.andE₁ hd)
        (GaussianNamedDifference.sub_add_cancel exponentF exponentF x y hx.andE₁ hy.andE₁))))
    (GaussianGammaAdjacentCutoff.multiply_cross ComplexPhase.nameF ComplexPhase.nameF
      (GaussianRadiusExponentialName.nameF exponentDifferenceF) _
      (data M spos sneg sden) (data M spos sneg sden) _ _ hH hH
      (GaussianRadiusExponentialName.name_regular _ _ _ hin)
      (GaussianExactDiskShrinking.exponential_near_one exponentDifferenceF d A B C hB hAB hd he).andE₁
      (cross_refl _ _ hH)
      (GaussianExactDiskExponential.original_exp_equiv_shrunk_unit exponentDifferenceF _ d A B C hin hB hAB he))

/-- Transfer an envelope on the difference of two compiled exponents to their literal phases. -/
theorem sample_of_difference_envelope_unit (p q N tpos tneg den M spos sneg sden A B C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] source M sden) (hB : Γ ⊢[PRAAx] le one B)
    (hAB : Γ ⊢[PRAAx] le A B)
    (he : Γ ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF
      (exponentDifferenceData N tpos tneg den M spos sneg sden) A B C) : Γ ⊢[PRAAx]
    distanceBounded (sample p N tpos tneg den) (sample q M spos sneg sden)
      (num 3*A*unit p*unit q+B*(unit p+unit q)) (B*unit p*unit q) :=
  distance_congr (.eqRefl _) (.eqRefl _)
    (by unfold GaussianNamedSmallPerturbationTransport.budgetNumerator; ipra_ring) (.eqRefl _)
    (GaussianNamedUnitPrefactorTransport.independent_error ComplexPhase.nameF _ ComplexPhase.nameF
      (data M spos sneg sden) _ (data N tpos tneg den) A B p q hB
      (ComplexPhase.name_regular M spos sneg sden hM.andE₁)
      (prefactor_samples M spos sneg sden hM)
      (GaussianExactDiskShrinking.exponential_near_one exponentDifferenceF _ A B C hB hAB
        (GaussianNamedDifference.name_regular exponentF exponentF _ _
          (ComplexPhase.exponent_regular N tpos tneg den hN)
          (ComplexPhase.exponent_regular M spos sneg sden hM.andE₁)) he).andE₂
      (phase_product_of_difference N tpos tneg den M spos sneg sden A B C hN hM hB hAB he))

/-- The original coarser transport bound remains available for callers. -/
theorem sample_of_difference_envelope (p q N tpos tneg den M spos sneg sden A B C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] source M sden) (hB : Γ ⊢[PRAAx] le one B)
    (hAB : Γ ⊢[PRAAx] le A B)
    (he : Γ ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF
      (exponentDifferenceData N tpos tneg den M spos sneg sden) A B C) : Γ ⊢[PRAAx]
    distanceBounded (sample p N tpos tneg den) (sample q M spos sneg sden)
      (num 9*A*unit p*unit q+B*(unit p+unit q)) (B*unit p*unit q) :=
  GaussianRationalDistanceOrder.distance_radius_mono_same
    (positive_product _ _ (positive_product _ _ hB (unit_positive p)) (unit_positive q))
    (le_of_eq_add (d := num 6*A*unit p*unit q) (by ipra_ring))
    (sample_of_difference_envelope_unit p q N tpos tneg den M spos sneg sden A B C hN hM hB hAB he)

/-- The adjacent literal phase samples use the unit magnitude of the
named prefactor, with coefficient three in the leading variation. -/
theorem sample_adjacent_unit (p q N tpos tneg den R : PTm n) (h : Γ ⊢[PRAAx] source N den)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one) (hRN : Γ ⊢[PRAAx] le R N) :
    Γ ⊢[PRAAx] distanceBounded (sample p (succ N) tpos tneg den) (sample q N tpos tneg den)
      (num 3*R*unit p*unit q+N*(unit p+unit q)) (N*unit p*unit q) :=
  sample_of_difference_envelope_unit p q (succ N) tpos tneg den N tpos tneg den R N (two*R+num 6)
    (le_trans h.andE₁ (le_succ_self N)) h h.andE₁ hRN (difference_envelope N tpos tneg den R h.andE₁ hR)

/-- Literal phase samples at neighboring positive integers differ by at most
`9R/N + 2^-p + 2^-q`, for an imaginary coefficient of magnitude at most `R ≤ N`. -/
theorem sample_adjacent (p q N tpos tneg den R : PTm n) (h : Γ ⊢[PRAAx] source N den)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one) (hRN : Γ ⊢[PRAAx] le R N) : Γ ⊢[PRAAx]
    distanceBounded (sample p (succ N) tpos tneg den) (sample q N tpos tneg den)
      (num 9*R*unit p*unit q+N*(unit p+unit q)) (N*unit p*unit q) :=
  sample_of_difference_envelope p q (succ N) tpos tneg den N tpos tneg den R N (two*R+num 6)
    (le_trans h.andE₁ (le_succ_self N)) h h.andE₁ hRN (difference_envelope N tpos tneg den R h.andE₁ hR)

/-- The Gaussian numerator has only its signed imaginary component. -/
theorem numerator_norm1 (tpos tneg : PTm n) : Γ ⊢[PRAAx]
    GaussianL1.norm1 (ComplexPhase.numerator tpos tneg) ≐ Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n) :=
  (congrAdd
    ((Foundations.GapDecision.zabs_congr (v := ZT.ofNat zero)
      (by simp only [ComplexPhase.numerator, ComplexLogarithmRemainder.eval_re_code])).eqTrans (GaussianL1.abs_ofNat _))
    (Foundations.GapDecision.zabs_congr (by simp only [ComplexPhase.numerator, ComplexLogarithmRemainder.eval_im_code]))).eqTrans
    (zero_add _)

/-- The literal imaginary coefficient has the exact numerical height
bound without rounding the ordinate up to an integer. -/
theorem coefficient_height_bound (tpos tneg den : PTm n) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (coefficient tpos tneg den)
      (Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)) den :=
  GaussianRationalMetric.bounded_of_same_denominator hden (ComplexPhase.coefficient_represents _ _ _ hden)
    (le_congr (ComplexLogarithmRemainder.normSq_neg _).eqSymm
      (congrMul (numerator_norm1 _ _) (numerator_norm1 _ _)) (GaussianL1.normSq_le_norm1_square _))

/-- A numerical bound on the signed numerator supplies the exact Gaussian coefficient bound. -/
theorem coefficient_bound (tpos tneg den R : PTm n) (hden : Γ ⊢[PRAAx] le one den)
    (habs : Γ ⊢[PRAAx] le (Foundations.GapDecision.zabs (⟨tpos, tneg⟩ : ZT n)) (R*den)) : Γ ⊢[PRAAx]
    bounded (coefficient tpos tneg den) R one :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hden (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) habs) (coefficient_height_bound tpos tneg den hden)

/-- The exact exponent difference across the base interval is bounded
at the original rational ordinate. -/
theorem exponent_base_interval (p N M tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (hden : Γ ⊢[PRAAx] le one den) :
    let A := Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)
    Γ ⊢[PRAAx] distanceBounded (ap2 exponentF p (exponentData M tpos tneg den))
      (ap2 exponentF p (exponentData N tpos tneg den))
      (A*(monus M N*unit p+two*N)) (den*(N*unit p)) :=
  exponent_interval p N M tpos tneg den _ den hN hNM hden (coefficient_height_bound tpos tneg den hden)

def baseIntervalNumerator (N M tpos tneg : PTm n) : PTm n :=
  Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)*monus M N

ipra_subst baseIntervalNumerator [Foundations.GapDecision.subst_zabs, ZT.subst]

private theorem base_interval_difference_bound (p N M tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (hden : Γ ⊢[PRAAx] le one den) :
    let R := Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)
    let A := baseIntervalNumerator N M tpos tneg
    let B := den*N
    Γ ⊢[PRAAx] bounded
      (ap2 exponentDifferenceF p (exponentDifferenceData M tpos tneg den N tpos tneg den))
      (A*unit p+(two*R+num 6)*B) (B*unit p) := by
  intro R A B
  have hB := positive_product _ _ hden hN
  exact exponentDifference_bound p M tpos tneg den N tpos tneg den A B (two*R) (le_trans hN hNM) hN hB
    (distance_radius_mono_same (positive_product _ _ hB (unit_positive p))
      (le_congr (by unfold A baseIntervalNumerator R; ipra_ring) (by unfold B; ipra_ring)
        (add_le_add₂ (le_refl (A*unit p)) (mul_le_mul_right (two*R*N) hden)))
      (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by unfold B; ipra_ring)
        (exponent_base_interval p N M tpos tneg den hN hNM hden)))

theorem base_interval_exponent_envelope (N M tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (hden : Γ ⊢[PRAAx] le one den) :
    let R := Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)
    let A := baseIntervalNumerator N M tpos tneg
    let B := den*N
    Γ ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF
      (exponentDifferenceData M tpos tneg den N tpos tneg den) A B (two*R+num 6) := by
  intro R A B
  dsimp only [A, B, R]
  ipra_enter with [hN, hNM, hden] using [subst_exponentDifferenceData, subst_baseIntervalNumerator,
    Foundations.GapDecision.subst_zabs, ZT.subst, two, one]
  exact base_interval_difference_bound (var 0) (Syn.shift N) (Syn.shift M) (Syn.shift tpos)
    (Syn.shift tneg) (Syn.shift den) hN hNM hden

/-- Variation of the literal phase at a fixed rational ordinate when
its base changes, at independent external observation clocks. -/
theorem sample_base_interval (p q N M tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (hden : Γ ⊢[PRAAx] le one den)
    (room : Γ ⊢[PRAAx] le (baseIntervalNumerator N M tpos tneg) (den*N)) :
    let A := baseIntervalNumerator N M tpos tneg
    let B := den*N
    Γ ⊢[PRAAx] distanceBounded (sample p M tpos tneg den) (sample q N tpos tneg den)
      (num 3*A*unit p*unit q+B*(unit p+unit q)) (B*unit p*unit q) :=
  sample_of_difference_envelope_unit p q M tpos tneg den N tpos tneg den _ _ _
    (le_trans hN hNM) (.andI hN hden) (positive_product _ _ hden hN) room
    (base_interval_exponent_envelope N M tpos tneg den hN hNM hden)

/-- Closed adjacent-index variation with only integer guards on the encoded ordinate. -/
theorem sample_adjacent_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (source (var 2) (var 5) ⟶
      le (Foundations.GapDecision.zabs (⟨var 3, var 4⟩ : ZT 7)) (var 6*var 5) ⟶ le (var 6) (var 2) ⟶
      distanceBounded (sample (var 0) (succ (var 2)) (var 3) (var 4) (var 5))
        (sample (var 1) (var 2) (var 3) (var 4) (var 5))
        (num 9*var 6*unit (var 0)*unit (var 1)+var 2*(unit (var 0)+unit (var 1)))
        (var 2*unit (var 0)*unit (var 1))) :=
  closeUniv 7 (.impI (.impI (.impI
    (sample_adjacent _ _ _ _ _ _ _ hyp2 (coefficient_bound _ _ _ _ hyp2.andE₂ Prf.hyp1) Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseVariation
