import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskSquaredNormLogVariation
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DyadicLogBound

/-! Turn actual value margins and magnitude bounds on the real axis
into the numerical bounds for the original squared-norm logarithm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryRealLLogBounds

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (ofGaussian_represents positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (qone qone_bounded bounded_difference_one)
open GaussianRationalLowerBounds (lower lower_from_representation lower_to_cleared norm_positive)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalDistanceOrder (distance_congr)
open CountedDiskMercatorLogStep (normNum normDen norm_den_positive)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskSquaredNormLogVariation (sample_variation)
open GaussianPositiveRationalLogarithm (source)
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open CountedDiskDyadicLog (logTwo scaled)
open ComplexLogarithmRemainder (oneCode normSq_one)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_lower (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] lower (qone : PTm n) one B :=
  lower_from_representation qone oneCode one one B (le_refl _) hB (ofGaussian_represents _ _ (le_refl _))
    (le_congr (by ipra_ring) ((Common.mul_one_right _).eqSymm.eqTrans
      (congrMul (.eqRefl _) normSq_one.eqSymm)) (Common.mul_le_mul hB hB))

def logCap (A B : PTm n) : PTm n := (B*B)*((A+one)*(A+one))+num 42

ipra_subst logCap

/-- A uniform lower and upper radius gives a uniform bound on every
original norm-log sample, with no dependence on the sample denominator. -/
theorem log_bounded (p z A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (lowerZ : Γ ⊢[PRAAx] lower z one B) (upperZ : Γ ⊢[PRAAx] bounded z A one) :
    Γ ⊢[PRAAx] bounded (logSample p z) (logCap A B) one := by
  let U := unit p
  let E := (B*B)*((A+one)*(A+one))
  have hU := unit_positive (Γ := Γ) p
  have first := sample_variation p z qone A one (A+one) one B (le_refl _) hB upperZ qone_bounded
    lowerZ (unit_lower B hB) (bounded_difference_one upperZ qone_bounded)
  have second := (GaussianReconstructionRoots.distance_zero_iff (logSample p qone) (num 25) U hU).iffMp
    (CountedDiskMercatorFactorLog.center_sample_error p)
  have raw := GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _
    (positive_product _ _ (le_refl one) hU) hU first second
  have pay : Γ ⊢[PRAAx] le (E*U*U+num 42*U) (E*U*U+num 42*U*U) :=
    add_le_add_left (E*U*U)
      (le_congr (Common.mul_one_right _ ) (.eqRefl _) (mul_le_mul_left (num 42*U) hU))
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ (positive_product _ _ (le_refl one) hU) hU)
    (le_refl one) (le_congr (by dsimp only [E,U]; ipra_ring) (by unfold logCap; dsimp only [E,U]; ipra_ring) pay) raw

/-- A principal modulus at least a dyadic power gives a matching
lower bound on the actual squared-norm log observation. -/
theorem log_dyadic_lower (p z m : PTm n) (h : Γ ⊢[PRAAx] lower z (unit m) one) :
    Γ ⊢[PRAAx] rationalLE (scaled (two*m) (logTwo p))
      (add (fstT (logSample p z)) (fraction (num 4+num 4*m) (unit p))) := by
  have hs : Γ ⊢[PRAAx] source (normNum z) (normDen z) :=
    .andI (norm_positive z (unit m) one (unit_positive m) (le_refl _) h) (norm_den_positive z)
  have clear := lower_to_cleared z (rawGaussian z) (rawDen z) (unit m) one
    (raw_den_positive z) (le_refl _) (raw_represents z) h
  have pwTwo : Γ ⊢[PRAAx] pw two (two*m) ≐ unit m*unit m :=
    (congrPw (.eqRefl two) (by ipra_ring : Γ ⊢[PRAAx] two*m ≐ m+m)).eqTrans (pw_add two m m)
  have above : Γ ⊢[PRAAx] le (normDen z*pw two (two*m)) (normNum z) :=
    le_congr ((congrMul pwTwo.eqSymm (.eqRefl (normDen z))).eqTrans (mul_comm _ _))
      ((congrMul (one_mul one) (.eqRefl _)).eqTrans (one_mul _)) clear
  have order := CountedDiskDyadicLog.dyadic_lower p (normNum z) (normDen z) (two*m) hs above
  have slack : Γ ⊢[PRAAx] fraction (num 4+two*(two*m)) (unit p) ≐ fraction (num 4+num 4*m) (unit p) := by
    ipra_congr (fraction (var 0) (var 1) : PTm 2) with [by ipra_ring, Prf.eqRefl (unit p)]
  exact RationalArgmin.rationalLE_congr (.eqRefl _) (RationalAlgebra.add_congr (.eqRefl _) slack) order

#print axioms log_bounded
#print axioms log_dyadic_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryRealLLogBounds
