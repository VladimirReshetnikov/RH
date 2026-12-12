import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonComparison

/-! # Finite Harnack inequality for the literal real Mercator sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorHarnack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded)
open GaussianBalancedRadiusSyntax (unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalArithmetic (add multiply negative)
open RationalAlgebra (add_congr add_associative add_commutative multiply_congr multiply_add
  multiply_negative multiply_commutative negative_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalValueBounds (radius_symmetric upper_of_radius upper_mono_den)
open RationalConvexEndpointBudget (order_of_upper)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalSyntheticBounds (add_monotone)
open CountedDiskMercatorCenter (plain_center_error)
open CountedDiskMercatorRealMean (original_real_factor_mean)
open CountedDiskMercatorSchedule (slopes denominator outsideRoots)
open CountedDiskMercatorSum (seriesSum)
open CountedDiskPoissonKernelMean (query meanDepth meanOrbitPrecision)
open CountedDiskPoissonGeometricError (samples sampleCount)
open CountedDiskPoissonMass (mass_error)
open CountedDiskPoissonComparison (thirteen circleBound finite_comparison)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowerValue (C : PTm n) : PTm n := negative (multiply (fraction (num 12) one) C)

def error (C u : PTm n) : PTm n := add (add (multiply C (fraction one u)) (multiply thirteen (fraction one u))) (fraction one u)

private theorem one_sub_thirteen : Γ ⊢[PRAAx]
    add (fraction one one) (negative thirteen) ≐ negative (fraction (num 12 : PTm n) one) := by
  have h : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl _
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.add_guard _ _)
    (RationalArithmetic.negative_guard _)
    (RationalRepresentations.represents_add _ _ _ _ _ _ (fraction_represents one one h)
      (RationalRepresentations.represents_negative _ _ _ (fraction_represents (num 13) one h)))
    (RationalRepresentations.represents_negative _ _ _ (fraction_represents (num 12) one h))
    (positive_product _ _ h h) h
  apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat]; ipra_simps; ring

private theorem mul_zero (a : PTm n) : Γ ⊢[PRAAx] multiply a (fraction zero one) ≐ fraction zero one := by
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (RationalRepresentations.represents_multiply _ _ _ _ _ _ (RationalRepresentations.represents_self a)
      (fraction_represents zero one (le_refl one)))
    (fraction_represents zero one (le_refl one))
    (positive_product _ _ (RationalArgmin.denominator_positive a) (le_refl one)) (le_refl one)
  apply ZT.derive; simp [ZT.toZ_mul, ZT.toZ_ofNat]

private theorem lower_identity (C : PTm n) (hc : Γ ⊢[PRAAx] RationalNormalForm.wellFormed C) :
    Γ ⊢[PRAAx] add C (negative (multiply thirteen C)) ≐ lowerValue C :=
  ((multiply_add C (fraction one one) (negative thirteen)).eqTrans
    (add_congr (RationalSumConstants.multiply_one_right C hc)
      ((multiply_negative C thirteen).eqTrans (negative_congr (multiply_commutative C thirteen))))).eqSymm.eqTrans
    ((multiply_congr (.eqRefl _) one_sub_thirteen).eqTrans
      ((multiply_negative _ _).eqTrans (negative_congr (multiply_commutative _ _))))

/-- Propagate the three scalar approximation errors through the
normalized positive-kernel comparison. -/
theorem lower_of_means (C u m p w x : PTm n)
    (hC : Γ ⊢[PRAAx] sign C) (hc : Γ ⊢[PRAAx] RationalNormalForm.wellFormed C)
    (hm : Γ ⊢[PRAAx] rationalLE (fraction one one) (add m (fraction one u)))
    (hp : Γ ⊢[PRAAx] rationalLE (fraction zero one) (add p (fraction one u)))
    (hw : Γ ⊢[PRAAx] rationalLE w (add x (fraction one u)))
    (h : Γ ⊢[PRAAx] rationalLE
      (add (multiply C m) (multiply thirteen p)) (add (multiply thirteen C) w)) :
    Γ ⊢[PRAAx] rationalLE (lowerValue C) (add x (error C u)) :=
  let e := fraction one u; let E := add (multiply C e) (multiply thirteen e); let B := multiply thirteen C
  rationalLE_congr (lower_identity C hc)
    ((add_congr ((add_congr (add_commutative B x) (.eqRefl _)).eqTrans (RationalAlgebra.swap_tail x B _)) (.eqRefl _)).eqTrans
      (RationalHalfNinthProductLower.add_negative_cancel _ B (RationalArithmetic.add_guard _ _)))
    (add_monotone _ _ _ _
      (transitive
        (rationalLE_congr
          ((add_congr (RationalSumConstants.multiply_one_right C hc) (mul_zero _)).eqTrans
            (RationalReciprocalPowerTail.add_zero_right C hc))
          ((add_congr (multiply_add C m e) (multiply_add thirteen p e)).eqTrans (RationalAlgebra.add_shuffle _ _ _ _))
          (add_monotone _ _ _ _ (RationalArithmetic.multiply_monotone C _ _ hC hm)
            (RationalArithmetic.multiply_monotone thirteen _ _
              (GaussianRationalL1.nonnegative_of_representation _ _ _ (le_refl one)
                (fraction_represents (num 13) one (le_refl one))) hp)))
        (transitive (add_monotone _ _ _ _ h (reflexive E))
          (rationalLE_congr (.eqRefl _)
            (((add_congr (add_associative B x e).eqSymm (.eqRefl E)).eqTrans
              (add_associative (add B x) e E)).eqTrans (add_congr (.eqRefl _) (add_commutative e E)))
            (add_monotone _ _ _ _ (add_monotone _ _ _ _ (reflexive B) hw) (reflexive E)))))
      (reflexive (negative B)))

/-- Given a common boundary cap for the literal finite real logarithm
samples, their real value at the original interior query is bounded
below by minus twelve times that cap, with a paid finite error. -/
theorem original_lower (R U k r v C : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] outsideRoots U) (hv : Γ ⊢[PRAAx] bounded v (num 12) one)
    (hc : Γ ⊢[PRAAx] RationalNormalForm.wellFormed C) (hC : Γ ⊢[PRAAx] sign C)
    (hcircle :
      let S := slopes R U
      let N := length R+length U
      let K := k+num 4
      let d := CountedDiskMercatorSum.degree N (denominator U) K
      let P := CountedDiskMercatorSum.polynomial S N d
      let p := CountedDiskPoissonPolynomialError.precision P d K
      Γ ⊢[PRAAx] circleBound S N (d+r) (samples (meanDepth d p) (meanOrbitPrecision d p))
        (sampleCount (meanDepth d p)) C) :
    let S := slopes R U
    let N := length R+length U
    let K := k+num 4
    let d := CountedDiskMercatorSum.degree N (denominator U) K
    Γ ⊢[PRAAx] rationalLE (lowerValue C) (add (fstT (seriesSum S N (d+r) (query v))) (error C (unit k))) := by
  dsimp only
  let S := slopes R U; let N := length R+length U; let K := k+num 4
  let d := CountedDiskMercatorSum.degree N (denominator U) K
  let P := CountedDiskMercatorSum.polynomial S N d
  let p := CountedDiskPoissonPolynomialError.precision P d K
  exact lower_of_means _ _ _ _ _ (fstT (seriesSum S N (d+r) (query v))) hC hc
    (order_of_upper _ _ _ _ (unit_positive k) (upper_mono_den (unit_positive p)
      (pw_le_pw_exp (Common.one_le_succ one) (le_trans (le_add_right k (num 4)) (le_add_right K _)))
      (upper_of_radius _ _ _ _ (radius_symmetric _ _ _ _ (mass_error d p v hv)))))
    (rationalLE_congr RationalGaussianRealPart.real_zero (.eqRefl _)
      (order_of_upper _ _ _ _ (unit_positive k)
        (upper_of_radius _ _ _ _ (radius_symmetric _ _ _ _ (plain_center_error R U k r hR hU)))))
    (order_of_upper _ _ _ _ (unit_positive k) (upper_of_radius _ _ _ _ (original_real_factor_mean R U k r v hR hU hv)))
    (finite_comparison S N (d+r) (meanDepth d p) (meanOrbitPrecision d p) v C hcircle hv)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorHarnack
