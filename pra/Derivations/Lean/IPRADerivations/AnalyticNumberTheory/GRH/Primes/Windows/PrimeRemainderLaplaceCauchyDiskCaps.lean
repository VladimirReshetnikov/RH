import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCauchyScaledCircle
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCauchyMomentCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCoefficientBuffer
import IPRADerivations.Foundations.NumeralPowers

/-! The radius-four germ bound and radius-one-eighth defect bound give
the two original Cauchy payments on the actual finite Laplace moments. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLaplaceCauchyDiskCaps

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCoefficientL1 (subCoefficients)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalFubini (column)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded distanceBounded qsub_canonical)
open GaussianRationalReciprocal (bound_congr)
open PrimeRemainderCauchyPolynomialDifference (difference_length difference_coefficient)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle coefficient_bound)
open PrimeRemainderLaplaceCauchyMomentCaps (estimates cauchy_caps_from_coefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length coefficient_at subst_buffer)
open PrimeRemainderPositiveLaplaceCauchyPayment (cauchyCaps)
open PrimeRemainderPositiveLaplaceMoments (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At radius four the j-th coefficient is bounded by B/4^j. -/
theorem outer_circle_coefficient (C d j B : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (hc : Γ ⊢[PRAAx] canonical (coefficient C d j))
    (large : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 4) one) B one) :
    Γ ⊢[PRAAx] bounded (coefficient C d j) B (unit (two*j)) :=
  bound_congr (.eqRefl _) ((congrMul (pw_base_one j) (.eqRefl B)).eqTrans (one_mul B))
    ((Common.mul_one_right _).eqTrans (pw_pow_numeral 2 2 j))
    (coefficient_bound C d j (num 4) one B one hC hj hc (Common.one_le_succ (num 3))
      (le_refl one) (le_refl one) large)

/-- An error of 2^-p at radius 1/8 gives a coefficient error of 8^j/2^p. -/
theorem inner_circle_coefficient (F C d j p : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ d)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (small : Γ ⊢[PRAAx] defectCircle F C (radiusPoint one (num 8)) one (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (coefficient F d j) (coefficient C d j) (unit (num 3*j)) (unit p) := by
  have read := difference_coefficient (Γ := Γ) F C d j
  have can := GaussianRationalHorner.canonical_congr read (qsub_canonical (coefficient F d j) (coefficient C d j))
  exact bound_congr read ((Common.mul_one_right _).eqTrans (pw_pow_numeral 2 3 j))
    ((congrMul (pw_base_one j) (.eqRefl _)).eqTrans (one_mul _))
    (coefficient_bound (subCoefficients F C (succ d)) d j one (num 8) one (unit p) (difference_length F C d) hj can
      (le_refl one) (Common.one_le_succ (num 7)) (unit_positive p) (difference_circle F C d _ _ _ hF hC small))

/-- Read the first coefficient list as the actual Laplace moment table. -/
theorem buffer_inner_coefficient (weight argument : PTm 2) (N d x C p j : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (small : Γ ⊢[PRAAx] defectCircle (buffer weight argument d N x) C (radiusPoint one (num 8)) one (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (column (matrix weight argument) j N x) (coefficient C d j)
      (unit (num 3*j)) (unit p) :=
  GaussianRationalDistanceOrder.distance_congr (coefficient_at weight argument d N x j hj)
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (inner_circle_coefficient _ C d j p (buffer_length weight argument d N x) hC hj small)

/-- The exact finite Laplace step now takes two finite disk comparisons
with the reference germ polynomial, at the original eight-to-one and
one-to-four radii of the normalized leftward coordinate. -/
theorem caps_from_disk_comparisons (weight argument : PTm 2) (N J x C d B p : PTm n)
    (hd : Γ ⊢[PRAAx] le J (succ d)) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d J)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (large : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 4) one) B one)
    (small : Γ ⊢[PRAAx] defectCircle (buffer weight argument d N x) C (radiusPoint one (num 8)) one (unit p)) :
    Γ ⊢[PRAAx] cauchyCaps weight argument N J x B p := by
  apply cauchy_caps_from_coefficients weight argument N J x C d B p hw ha
  unfold estimates
  ipra_enter [j] with [hd,hC,large,small] using
    [PrimeRemainderCauchyScaledCircle.subst_evaluatedCircle,subst_defectCircle,subst_length,subst_radiusPoint,
      GaussianCoefficientNameBounds.subst_unit,subst_buffer,PTm.subst_num]
  have live := lt_of_lt_of_le j hd
  exact .andI (outer_circle_coefficient _ _ (var 0) _ hC live (hcan.allOpen.wk.impE j) large)
    (buffer_inner_coefficient weight argument _ _ _ _ _ (var 0) hC live small)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLaplaceCauchyDiskCaps
