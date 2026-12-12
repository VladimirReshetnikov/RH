import IPRADerivations.Analysis.Euler.Integration.Parts.Grids.GaussianEulerIntegrationByPartsCofinalGrid
import IPRADerivations.Analysis.Euler.Integration.Parts.GaussianEulerIntegrationByPartsDomain
import IPRADerivations.Analysis.Euler.Integration.Parts.Endpoints.GaussianEulerIntegrationByPartsEndpointBudget
import IPRADerivations.Analysis.Euler.Integration.Parts.Grids.GaussianEulerIntegrationByPartsNormalizedGrid

/-!
# Euler integration by parts on the original Gamma names

The unshifted and shifted Euler integrands use the same positive cutoff
and the same refined grid. The endpoint bounds and the finite telescope
control the grid residual. Readback to the two actual improper names
then gives the recurrence, and the original Euler integral identification
transfers it to the original reciprocal Gamma programs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerIntegrationByPartsRecurrence

open_ipra
open GaussianEulerIntegralGammaIdentification (source subst_source improper_source original_Euler_integral_is_Gamma)
open GaussianEulerIntegrationByPartsDomain (productF productData gammaProductF gammaProductData)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaReciprocalInverse (gammaF gammaData)
open GaussianEulerCutoffCauchyComparison (observation)
open GaussianGammaIntegralCutoffs (etaDen top)
open GaussianGammaCompactQuadratureBoundary (width)
open GaussianCompactRiemannName (quadrature)
open GaussianEulerIntegrandName (evaluatorF fixedData)
open GaussianRationalHorner (ofGaussian qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameEquivalence (crossEquivalent cross_at cross_symm cross_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def originalGrid (p t q z R B k A : PTm n) : PTm n :=
  quadrature evaluatorF p (GaussianEulerIntegrationByPartsCofinalGrid.cells t q k A R)
    one (width k A R) (etaDen k A R) (fixedData z B)

private theorem grid_to_cutoff (p t z R B k A : PTm n)
    (h : Γ ⊢[PRAAx] source z R B A)
    (hp : Γ ⊢[PRAAx] le (GaussianEulerIntegrationByPartsCofinalGrid.minimumObservation t (succ t) k A R) p) :
    Γ ⊢[PRAAx] distanceBounded (originalGrid p t (succ t) z R B k A) (observation (succ t) z R B k A) one (unit t) :=
  distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive t)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (GaussianEulerLowerCofinalQuadrature.three_slack t)
      (GaussianExponentialReference.unit_monotone (add_le_add_right _ (le_succ_self t)))))
    (GaussianEulerIntegrationByPartsCofinalGrid.original_refined_euler_observations p t (succ t) z R B k A
      h.andE₁.andE₂.andE₁ hp)

private theorem compare_original_integral_queries (p t z R B A k : PTm n)
    (h : Γ ⊢[PRAAx] source z R B A) (hShift : Γ ⊢[PRAAx] source (shifted z B) R B A)
    (hk : Γ ⊢[PRAAx] le t k)
    (hp : Γ ⊢[PRAAx] le (GaussianEulerIntegrationByPartsCofinalGrid.minimumObservation t (succ t) k A R) p)
    (hGrid : Γ ⊢[PRAAx] distanceBounded (qmul (ofGaussian z B) (originalGrid p t (succ t) z R B k A))
      (originalGrid p t (succ t) (shifted z B) R B k A) (num 5) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 productF t (productData z R B A))
      (ap2 GaussianEulerImproperName.nameF t (GaussianEulerImproperName.data (shifted z B) R B A))
      (num 3*R+num 8) (unit t) := by
  let U := unit t
  have hu := unit_positive (Γ := Γ) t
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ (two*R) (R+(num 5+(one+two))) U hu
      (GaussianEulerIntegrationByPartsDomain.original_product_to_fixed_cutoff t (succ t) k z R B A h hk (le_refl _))
      (distance_triangle_same _ _ _ R (num 5+(one+two)) U hu
        (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] R*one ≐ R) (.eqRefl _)
          (GaussianApproximateInverseDistance.multiply_distance (ofGaussian z B) _ _ R one U hu
            (GaussianEulerIntegrationByPartsDomain.original_input_bound z R B A h)
            (distance_symmetric _ _ _ _ hu (grid_to_cutoff p t z R B k A h hp))))
        (distance_triangle_same _ _ _ (num 5) (one+two) U hu hGrid
          (distance_triangle_same _ _ _ one two U hu (grid_to_cutoff p t (shifted z B) R B k A hShift hp)
            (distance_symmetric _ _ _ _ hu (distance_radius_mono _ _ _ _ two U (positive_product _ _ hu hu) hu
              (le_of_eq_add (d := zero) (by ipra_ring))
              (GaussianEulerLaterCutoffObservation.later_cutoff_observations t (succ t) t (shifted z B) R B A k
                (improper_source _ _ _ _ hShift) hk (le_refl _))))))))

private def diagonalRadius (R : PTm n) : PTm n := num 3*(R+one)+num 8

theorem original_integral_diagonal_recurrence (t z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) :
    Γ ⊢[PRAAx] distanceBounded (ap2 productF t (productData z (R+one) B A))
      (ap2 GaussianEulerImproperName.nameF t (GaussianEulerImproperName.data (shifted z B) (R+one) B A))
      (diagonalRadius R) (unit t) := by
  let S := R+one
  let q := succ t
  let k := GaussianEulerIntegrationByPartsEndpointBudget.cutoff t S
  let N := GaussianEulerIntegrationByPartsCofinalGrid.cells t q k A S
  let p := GaussianEulerIntegrationByPartsCofinalGrid.minimumObservation t q k A S +
    GaussianEulerIntegrationByPartsEndpointBudget.minimumObservation t k A S +
    GaussianFastValueCut.exponent (top k A S*GaussianEulerIntegrationByPartsNormalizedGrid.cost S (etaDen k A S) (top k A S)) t
  have both := GaussianEulerIntegrationByPartsDomain.common_sources z R B A h
  have hDisk := both.andE₁.andE₁.andE₂.andE₁
  have c0 : Γ ⊢[PRAAx] le (GaussianEulerIntegrationByPartsCofinalGrid.minimumObservation t q k A S) p :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have hN := GaussianEulerIntegrationByPartsCofinalGrid.cells_positive (Γ := Γ) t q k A S
  exact compare_original_integral_queries p t z S B A k both.andE₁ both.andE₂
    (le_trans (le_succ_self t) (GaussianEulerIntegrationByPartsEndpointBudget.cutoff_later t S)) c0
    (GaussianEulerIntegrationByPartsNormalizedGrid.original_product_shift_error t p N z S B one (width k A S) (etaDen k A S) (top k A S)
      (GaussianEulerIntegrationByPartsCofinalGrid.original_grid_source t q z S B k A hDisk).andE₁ hN (le_add_left _ _)
      (distance_symmetric _ _ _ _ (unit_positive t)
        (GaussianEulerIntegrationByPartsCofinalGrid.original_finite_error p t q z S B k A hDisk c0))
      (GaussianRationalReciprocal.bound_congr
        (GaussianRationalSyntheticDivision.qsub_congr (.eqRefl _)
          (GaussianEulerIntegrationByPartsGrid.primitive_numerator_congr _ _ _ _ _ _ (by ipra_ring))).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianEulerIntegrationByPartsEndpointBudget.original_affine_boundary_difference_small t p z S B k A N
          both.andE₁.andE₁ hN (le_refl _) (le_trans (le_add_left _ _) (le_add_right _ _)))))

private theorem improper_recurrence_from_diagonal (z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A)
    (diag : Γ ⊢[PRAAx] GaussianValueNormalizerExtensionality.rawDiagonal productF GaussianEulerImproperName.nameF
      (productData z (R+one) B A) (GaussianEulerImproperName.data (shifted z B) (R+one) B A) (diagonalRadius R)) :
    Γ ⊢[PRAAx] crossEquivalent productF GaussianEulerImproperName.nameF
      (productData z (R+one) B A) (GaussianEulerImproperName.data (shifted z B) (R+one) B A) := by
  have both := GaussianEulerIntegrationByPartsDomain.common_sources z R B A h
  exact GaussianNameRingLaws.equivalent_of_envelope _ _ _ _ (diagonalRadius R)
    (GaussianNameArithmetic.multiply_fast GaussianGammaCanonicalExponent.constantF GaussianEulerImproperName.nameF
      (ofGaussian z B) (GaussianEulerImproperName.data z (R+one) B A)
      (GaussianGammaCanonicalExponent.constant_regular (ofGaussian z B))
      (GaussianEulerImproperName.name_regular z (R+one) B A (improper_source z (R+one) B A both.andE₁)))
    (GaussianEulerImproperName.name_regular (shifted z B) (R+one) B A (improper_source (shifted z B) (R+one) B A both.andE₂)) diag

private theorem gamma_recurrence_from_improper (z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A)
    (hI : Γ ⊢[PRAAx] crossEquivalent productF GaussianEulerImproperName.nameF
      (productData z (R+one) B A) (GaussianEulerImproperName.data (shifted z B) (R+one) B A)) :
    Γ ⊢[PRAAx] crossEquivalent gammaF gammaProductF
      (gammaData (shifted z B) (R+one) B A) (gammaProductData z R B A) :=
  cross_symm _ _ _ _ (cross_trans _ _ _ _ _ _ (GaussianEulerIntegrationByPartsDomain.original_product_overlap z R B A h)
    (cross_trans _ _ _ _ _ _ hI
      (original_Euler_integral_is_Gamma (shifted z B) (R+one) B A (GaussianEulerIntegrationByPartsDomain.common_sources z R B A h).andE₂)))

theorem original_improper_Euler_IBP_recurrence (z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) :
    Γ ⊢[PRAAx] crossEquivalent productF GaussianEulerImproperName.nameF
      (productData z (R+one) B A) (GaussianEulerImproperName.data (shifted z B) (R+one) B A) := by
  apply improper_recurrence_from_diagonal z R B A h
  ipra_enter with [hs := h] using [subst_source]
  simpa only [GaussianValueNormalizerExtensionality.rawDiagonal, diagonalRadius, Syn.shift,
    GaussianEulerIntegrationByPartsDomain.subst_productData, GaussianEulerImproperName.subst_data,
    GaussianGammaEulerHeadShift.subst_shifted, PTm.subst_add, PTm.subst_mul,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    LeanProofs.IPRA.PTm.subst_num] using
      original_integral_diagonal_recurrence (var 0) (Syn.shift z) (Syn.shift R) (Syn.shift B) (Syn.shift A) hs

theorem original_Gamma_IBP_recurrence (z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) :
    Γ ⊢[PRAAx] crossEquivalent gammaF gammaProductF
      (gammaData (shifted z B) (R+one) B A) (gammaProductData z R B A) :=
  gamma_recurrence_from_improper z R B A h (original_improper_Euler_IBP_recurrence z R B A h)

theorem actual_original_improper_Euler_IBP_recurrence_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (source (var 0) (var 1) (var 2) (var 3) ⟶
        crossEquivalent productF GaussianEulerImproperName.nameF
          (productData (var 0) (var 1+one) (var 2) (var 3))
          (GaussianEulerImproperName.data (shifted (var 0) (var 2)) (var 1+one) (var 2) (var 3))) :=
  closeUniv 4 (.impI (original_improper_Euler_IBP_recurrence _ _ _ _ Prf.hyp0))

theorem actual_original_Gamma_IBP_recurrence_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (source (var 0) (var 1) (var 2) (var 3) ⟶
        crossEquivalent gammaF gammaProductF
          (gammaData (shifted (var 0) (var 2)) (var 1+one) (var 2) (var 3))
          (gammaProductData (var 0) (var 1) (var 2) (var 3))) :=
  closeUniv 4 (.impI (original_Gamma_IBP_recurrence _ _ _ _ Prf.hyp0))

theorem actual_original_Gamma_IBP_recurrence_independent_queries_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
      (source (var 2) (var 3) (var 4) (var 5) ⟶
        distanceBounded
          (ap2 gammaF (var 0) (gammaData (shifted (var 2) (var 4)) (var 3+one) (var 4) (var 5)))
          (ap2 gammaProductF (var 1) (gammaProductData (var 2) (var 3) (var 4) (var 5)))
          (unit (var 0)+unit (var 1)) (unit (var 0)*unit (var 1))) :=
  closeUniv 6 (.impI (cross_at _ _ _ _ _ _ (original_Gamma_IBP_recurrence _ _ _ _ Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianEulerIntegrationByPartsRecurrence
