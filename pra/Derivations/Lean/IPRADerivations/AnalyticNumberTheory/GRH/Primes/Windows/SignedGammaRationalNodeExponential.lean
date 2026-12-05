import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaNamedExponentialPowers
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderLinear

/-!
# Read each exponential node at a single rational argument

The bounded integer exponential names compute the exponential of a
scaled exact input. Read their scaled input at the rational argument
minus i*A/(F*S), even when the direct exponential uses a different
radius and its own sample schedule.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaRationalNodeExponential

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale eval_re_code eval_im_code)
open GaussianBoundedIntegerExponentialSample (sampleBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at)
open GaussianNameRingLaws (negativeF negativeData)
open GaussianNamedNaturalScale (sample_at)
open GaussianPositiveRationalExponentialDecay (actual_positive_input negData negF)
open GaussianRationalDistanceOrder (distance_triangle_same)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical positive_product represents_congr qzero)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product natScale_canonical natScale_congr natScale_represents natScale_sub)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_zero_left qsub_congr)
open SignedGammaExponentialRateStep (multiplier)
open SignedGammaNamedExponentialRate (cutoff)
open SignedGammaNamedExponentialPowers (exponentialAt multiplier_power_against_exponential)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scale_radius (i A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] natScale i (radiusPoint A B) ≐ radiusPoint (i*A) B := by
  have coords : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (scale i (radiusNumerator A)) (radiusNumerator (i*A)) := by
    apply GaussianRootAlgebra.equal_of_values
    all_goals
      simp only [radiusNumerator,GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,
        eval_re_code,eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      try ring
  exact canonical_unique _ _ _ _ (natScale_canonical _ _) (ofGaussian_canonical _ _ hB) hB
    (represents_congr (.eqRefl _) coords (.eqRefl _) (natScale_represents i _ _ _ hB (radius_represents A B hB)))
    (radius_represents (i*A) B hB)

private theorem negative_argument (p E i A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    let f := negativeF constantF
    let x := negativeData (radiusPoint A B)
    let y := negativeData (radiusPoint (i*A) B)
    Γ ⊢[PRAAx] GaussianNamedNaturalScale.sample f p E i x ≐ ap2 f p y := by
  intro f x y
  have neg := GaussianNamedRealOrderLinear.negative_constant_at (Γ := Γ) (radiusPoint A B) (GaussianNamedNaturalScale.clock p E)
  have z := (natScale_as_product (Γ := Γ) i qzero).eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative (naturalPoint i) qzero).eqTrans (qmul_zero_left _))
  exact (sample_at f p E i x).eqTrans
    ((natScale_congr (.eqRefl i) neg).eqTrans
      ((natScale_sub i qzero (radiusPoint A B)).eqSymm.eqTrans
        ((qsub_congr z (scale_radius i A B hB)).eqTrans
          (GaussianNamedRealOrderLinear.negative_constant_at (radiusPoint (i*A) B) p).eqSymm)))

theorem multiplier_power_against_rational_node (A F S C p E i : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S)
    (cap : Γ ⊢[PRAAx] le A (C*F)) (small : Γ ⊢[PRAAx] le C S)
    (hE : Γ ⊢[PRAAx] le one E) (hi : Γ ⊢[PRAAx] le i E) :
    Γ ⊢[PRAAx] distanceBounded (power (multiplier A F S (cutoff A p)) i)
      (ap2 negF p (negData (i*A) (F*S) one)) (sampleBudget E i (A+one) one (num 4)+two) (unit p) := by
  let B := F*S
  let f := negativeF constantF
  let x := negativeData (radiusPoint A B)
  let y := negativeData (radiusPoint (i*A) B)
  let R := A+one
  let R' := i*A+one
  let H := GaussianNamedNaturalScale.nameF f
  let data := GaussianNamedNaturalScale.data E i x
  have hB := positive_product F S hF hS
  have inputA := GaussianExponentialInverse.negative_input constantF R (radiusPoint A B) (actual_positive_input A B one hB)
  have inputJ := GaussianExponentialInverse.negative_input constantF R' (radiusPoint (i*A) B) (actual_positive_input (i*A) B one hB)
  have ir := GaussianNamedNaturalScale.exponential_input f E i R x inputA hi
  have arg : Γ ⊢[PRAAx] crossEquivalent H f data y := by
    apply GaussianNameConjugation.equal_samples_cross H f data y ir.andE₁ inputJ.andE₁
    refine .allI ?_
    have hbShift : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift B) := Order.shift_one_le hB
    simpa only [GaussianNameConjugation.pointwiseEqual, H, f, data, x, y, Syn.shift,
      GaussianNamedNaturalScale.sample, GaussianNamedNaturalScale.subst_data, GaussianNameRingLaws.subst_negativeData,
      GaussianDominantPairAlgebra.subst_radiusPoint, subst_ap2, PTm.subst_mul] using
      (negative_argument (var 0) (Syn.shift E) (Syn.shift i) (Syn.shift A) (Syn.shift B) hbShift)
  have compared := GaussianExponentialRadiusIndependence.independent_radii_proper H f
    (GaussianNamedNaturalScale.radius E R) R' data y ir inputJ arg
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive p)
    (multiplier_power_against_exponential A F S C p E i hF hS cap small hE hi)
    (cross_diagonal_at p compared)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaRationalNodeExponential
