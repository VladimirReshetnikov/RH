import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorFactorLog
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskProductLogFold
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Increments.GaussianPositiveRationalLogarithmVariation
import IPRADerivations.Core.OrderTactics

/-! A modulus of continuity for the actual logarithm of a Gaussian
rational's squared norm, including a small product error at one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskSquaredNormLogVariation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (qone qone_bounded)
open GaussianRationalLowerBounds (lower lower_congr lower_to_cleared norm_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalFiniteLowerProduct (factorsLower)
open GaussianRationalPowerDifference (distance_refl_zero)
open CountedDiskMercatorLogStep (normNum normDen norm_den_positive read_norm)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskProductLogFold (logSum fold_log)
open GaussianPositiveRationalLogarithm (source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem norm_source (z L : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] lower z one L) :
    Γ ⊢[PRAAx] source (normNum z) (normDen z) ⋏ le (normDen z) ((L*L)*normNum z) := by
  have read := lower_to_cleared z (rawGaussian z) (rawDen z) one L
    (raw_den_positive z) hL (raw_represents z) h
  exact .andI (.andI (norm_positive z one L (le_refl one) hL h) (norm_den_positive z))
    (le_congr (by unfold normDen; ipra_ring) (.eqRefl _) read)

/-- At a common clock, the error is the geometric norm variation times
the squared reciprocal margin, plus the logarithm observation error. -/
theorem sample_variation (p z w A B C D L : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hL : Γ ⊢[PRAAx] le one L)
    (hz : Γ ⊢[PRAAx] bounded z A one) (hw : Γ ⊢[PRAAx] bounded w B one)
    (lowZ : Γ ⊢[PRAAx] lower z one L) (lowW : Γ ⊢[PRAAx] lower w one L)
    (near : Γ ⊢[PRAAx] distanceBounded z w C D) :
    Γ ⊢[PRAAx] distanceBounded (logSample p z) (logSample p w)
      (((L*L)*((A+B)*C))*unit p+num 17*D) (D*unit p) := by
  let E := (A+B)*C
  have zn := norm_source z L hL lowZ
  have wn := norm_source w L hL lowW
  have norm := distance_congr (GaussianRationalNormSquareTransport.actual_squared_norm z)
    (GaussianRationalNormSquareTransport.actual_squared_norm w) (.eqRefl E) (.eqRefl D)
    (GaussianRationalNormSquareTransport.distance z w A B C D hD hz hw near)
  have scalar := GaussianGammaRealValues.scalar_radius_of_embedded_distance _ _ E D hD norm
  have rho := RationalValueBounds.radius_congr (read_norm z) (read_norm w) (.eqRefl E) (.eqRefl D) scalar
  exact GaussianPositiveRationalLogarithmVariation.diagonal p (normNum z) (normDen z) (normNum w)
    (normDen w) (L*L) E D (.andI zn.andE₁ (.andI wn.andE₁ (.andI hD (.andI zn.andE₂ (.andI wn.andE₂ rho)))))

/-- The squared-norm log of a product within one half of one is small
at the original observation clock. -/
theorem sample_near_unit (p z C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] le (two*C) D) (h : Γ ⊢[PRAAx] distanceBounded z qone C D) :
    Γ ⊢[PRAAx] bounded (logSample p z) (num 12*C*unit p+num 42*D) (D*unit p) := by
  have half : Γ ⊢[PRAAx] distanceBounded z qone one two :=
    distance_radius_mono _ _ _ _ one two hD Common.one_le_two
      (le_congr (mul_comm two C) (one_mul D).eqSymm hC) h
  have oneLeft : Γ ⊢[PRAAx] monus two one ≐ one := Common.monus_of_eq (by ipra_ring)
  have low := GaussianRationalLowerPerturbation.lower_near_unit z one two Common.one_le_two Common.one_le_two half
  have lowZ : Γ ⊢[PRAAx] lower z one two :=
    lower_congr (.eqRefl _) oneLeft (.eqRefl _) low
  have lowW := lower_congr (.eqRefl (qone : PTm n)) oneLeft (.eqRefl _)
    (GaussianRationalLowerPerturbation.lower_near_unit (qone : PTm n) one two
      Common.one_le_two Common.one_le_two
      (GaussianRationalDistanceOrder.distance_radius_mono_same Common.one_le_two (zero_le one)
        (GaussianRationalPowerDifference.distance_refl_zero qone two Common.one_le_two)))
  have cap := GaussianReconstructionRoots.norm_from_distance z qone one two one one
    Common.one_le_two (le_refl one) half qone_bounded
  have capZ : Γ ⊢[PRAAx] bounded z two one :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ Common.one_le_two (le_refl one))
      (le_refl one) (by ipra_le!) cap
  have estimate := sample_variation p z qone two one C D two hD Common.one_le_two capZ qone_bounded lowZ lowW h
  have merged := GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _
    (positive_product _ _ hD (unit_positive p)) (unit_positive p) estimate
    (GaussianReconstructionRoots.distance_zero_iff _ _ _ (unit_positive p) |>.iffMp
      (CountedDiskMercatorFactorLog.center_sample_error p))
  exact bounded_radius_mono _ _ _ _ _
    (positive_product _ _ (positive_product _ _ hD (unit_positive p)) (unit_positive p))
    (positive_product _ _ hD (unit_positive p)) (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) merged

/-- When an original value times its finite correction is near one,
the logarithm of the value plus the sum of the actual correction
factor logs is bounded by the paid product and observation errors. -/
theorem log_sum_near_unit (f : PTm 2) (p z N x A B C D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (lowerZ : Γ ⊢[PRAAx] lower z one A) (factors : Γ ⊢[PRAAx] factorsLower f N x B)
    (hD : Γ ⊢[PRAAx] le one D) (hC : Γ ⊢[PRAAx] le (two*C) D)
    (product : Γ ⊢[PRAAx] distanceBounded (qmul z (qprod f N x)) qone C D) :
    Γ ⊢[PRAAx] bounded (qadd (logSample p z) (logSum f N p x))
      (num 12*C*unit p+(num 72+num 5*N)*D) (D*unit p) := by
  let U := unit p
  let F := qprod f N x
  let l := logSample p z
  let r := logSample p F
  let S := logSum f N p x
  let L := logSample p (qmul z F)
  have hU := unit_positive (Γ := Γ) p
  have fold := fold_log f N B p x hB factors
  have logProduct := CountedDiskSquaredNormLogProduct.log_product_sample p z F A (pw B N)
    hA (pw_one_le hB N) lowerZ fold.andE₁
  have logSumError := GaussianNameArithmetic.sum_distance l l r S zero (num 25+num 5*N) U hU
    (distance_refl_zero l U hU) fold.andE₂
  have foldError := distance_symmetric L (qadd l S) _ U hU
    (distance_triangle_same _ _ _ _ _ _ hU logProduct logSumError)
  have near := sample_near_unit p (qmul z F) C D hD hC product
  have total := GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _ hU
    (positive_product _ _ hD hU) foldError near
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hU (positive_product _ _ hD hU))
    (positive_product _ _ hD hU) (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) total

#print axioms log_sum_near_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskSquaredNormLogVariation
