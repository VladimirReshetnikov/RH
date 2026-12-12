import IPRADerivations.Analysis.Polynomials.Representation.GaussianPolynomialScaling
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHorner
import IPRADerivations.Analysis.FiniteOperations.FiniteProducts.GaussianProductStability
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric

/-!
# Common-denominator rational finite root-product stability

The common-positive-D presentation of finite-demand source04
`lem:product-stability`. Roots are the actual decoded Gaussian integers
divided by D, the point radius is R/D, the coefficient tolerance is A/B,
and the output radius is P/Q. All degrees and codes are numerical inputs.

The original coefficient comparisons concern the actual normalized
rational coefficient producer. Integer coefficient scaling and homogeneous
Horner linearity derive the evaluation bound; no residual or successful
factor-search premise is accepted.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianRationalProductStability

open_ipra
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder (re im scale normSq bounded)
open LeanProofs.IPRA.Analysis.GaussianRootAlgebra
  (sub equal equal_of_values equal_re equal_im equal_of_code equal_trans equal_symm
    values_of_code re_scale im_scale re_sub im_sub re_zero im_zero normSq_equal)
open LeanProofs.IPRA.Analysis.GaussianPolynomialPerturbation (H)
open LeanProofs.IPRA.Analysis.GaussianPolynomialScaling (scaled crossErrors)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (scaledCoefficients)
open LeanProofs.IPRA.Analysis.GaussianRootProduct (coefficients evaluate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def sourceCondition (N D R A B P Q : PTm n) : Fm PTm n :=
  le (pw Q N*(N*pw R (pred N)*A)) (pw P N*B*pw D (pred N))

ipra_subst sourceCondition

theorem coefficient_leading (S T N D : PTm n) : Γ ⊢[PRAAx]
    equal (entry (scaledCoefficients T N D) zero) (entry (scaledCoefficients S N D) zero) := by
  have s := values_of_code (GaussianRationalHorner.scaled_coefficients_lookup (Γ := Γ) S N D zero (zero_le N))
  have t := values_of_code (GaussianRationalHorner.scaled_coefficients_lookup (Γ := Γ) T N D zero (zero_le N))
  refine equal_of_values ?_ ?_
  · rw [s.1,t.1]; simp only [GaussianRationalRootProduct.scaledCoefficient,re_scale]
    rw [equal_re (GaussianRootProduct.coefficients_monic S N),equal_re (GaussianRootProduct.coefficients_monic T N)]
  · rw [s.2,t.2]; simp only [GaussianRationalRootProduct.scaledCoefficient,im_scale]
    rw [equal_im (GaussianRootProduct.coefficients_monic S N),equal_im (GaussianRootProduct.coefficients_monic T N)]

/-- Actual scalar coefficient transformation followed by actual homogeneous
Horner is the scaled integer root-product evaluator. -/
theorem scaled_root_homogeneous (S N z D B : PTm n) : Γ ⊢[PRAAx]
    equal (H (scaled (scaledCoefficients S N D) B) z D (succ N))
      (scale (B*pw D N) (evaluate (coefficients S N) z)) :=
  equal_trans (GaussianPolynomialScaling.homogeneous_linearity (scaledCoefficients S N D) B z D (succ N)
      (le_congr (.eqRefl _) (GaussianRationalHorner.scaled_coefficients_length S N D).eqSymm (le_refl _)))
    (equal_trans (GaussianPolynomialScaling.scale_equal B (GaussianRationalHorner.scaled_homogeneous S N z D (succ N) (le_refl _)))
      (equal_trans (GaussianPolynomialScaling.scale_scale _ _ _)
        (GaussianPolynomialScaling.scale_equal _ (equal_of_code
          (congrAp3 GaussianRootProduct.hornerF (GaussianRootProduct.coefficients_length S N).eqSymm (.eqRefl _) (.eqRefl _))))))

theorem root_scaled_residual (S T N j D B : PTm n) (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx]
    equal (sub (H (scaled (scaledCoefficients T N D) B) (entry S j) D (succ N))
      (H (scaled (scaledCoefficients S N D) B) (entry S j) D (succ N)))
      (scale (B*pw D N) (evaluate (coefficients T N) (entry S j))) :=
  let root := GaussianRootProduct.listed_root_zero (Γ := Γ) S N j hj
  equal_trans (GaussianPolynomialPerturbation.sub_equal (scaled_root_homogeneous T N (entry S j) D B)
      (scaled_root_homogeneous S N (entry S j) D B))
    (equal_trans (GaussianPolynomialPerturbation.scale_sub _ _ _)
      (GaussianPolynomialScaling.scale_equal _ (equal_of_values
        (by simp only [re_sub]; rw [equal_re root,re_zero]; ring)
        (by simp only [im_sub]; rw [equal_im root,im_zero]; ring))))

/-- The only coefficient premise is the individual cleared comparison.
Its original normalized-rational producer is connected below. -/
theorem cleared_evaluation_bound (S T N j D R A B : PTm n)
    (hj : Γ ⊢[PRAAx] lt j N) (hD : Γ ⊢[PRAAx] le one D) (hDR : Γ ⊢[PRAAx] le D R)
    (hz : Γ ⊢[PRAAx] bounded (entry S j) R)
    (hErrors : Γ ⊢[PRAAx] crossErrors (scaledCoefficients S N D) (scaledCoefficients T N D) N A B (pw D N)) :
    Γ ⊢[PRAAx] le (((B*pw D N)*(B*pw D N))*normSq (evaluate (coefficients T N) (entry S j)))
      ((D*N*pw R (pred N)*(A*pw D N))*(D*N*pw R (pred N)*(A*pw D N))) :=
  let ss : Γ ⊢[PRAAx] le (succ N) (length (scaledCoefficients S N D)) :=
    le_congr (.eqRefl _) (GaussianRationalHorner.scaled_coefficients_length S N D).eqSymm (le_refl _)
  let ts : Γ ⊢[PRAAx] le (succ N) (length (scaledCoefficients T N D)) :=
    le_congr (.eqRefl _) (GaussianRationalHorner.scaled_coefficients_length T N D).eqSymm (le_refl _)
  le_congr (ComplexLogarithmRemainder.normSq_scale _ _) (.eqRefl _)
    (GaussianPolynomialPerturbation.bounded_of_equal (equal_symm (root_scaled_residual S T N j D B hj))
      (GaussianPolynomialPerturbation.homogeneous_horner_bound
        (scaled (scaledCoefficients S N D) B) (scaled (scaledCoefficients T N D) B) (entry S j) N D R (A*pw D N)
        (le_congr (.eqRefl _) (GaussianPolynomialScaling.scaled_length _ _).eqSymm ss)
        (le_congr (.eqRefl _) (GaussianPolynomialScaling.scaled_length _ _).eqSymm ts)
        (GaussianPolynomialScaling.scaled_leading _ _ B (le_trans (zero_lt_succ N) ss) (le_trans (zero_lt_succ N) ts) (coefficient_leading S T N D))
        hz hDR (le_trans hD hDR) (GaussianPolynomialScaling.scaled_coefficient_errors _ _ N A B (pw D N) ss ts hErrors)))

theorem positive_degree_power (D N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] pw D N ≐ pw D (pred N)*D :=
  (congrAp2 powF (Analysis.RationalIntegerNormalization.positive_form hN) (.eqRefl _)).eqTrans (pw_succ _ _)

theorem lifted_source_budget (N D R A B P Q E : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] sourceCondition N D R A B P Q) : Γ ⊢[PRAAx]
    le (pw Q N*(D*N*pw R (pred N)*(A*E))) (pw P N*B*pw D N*E) :=
  le_congr (by ipra_ring) (by apply deriveNat; ipra_simps; rw [natEq (positive_degree_power D N hN)]; ipra_simps; ring)
    (mul_le_mul_right (D*E) h)

/-- Original coefficient bounds derive the precise norm-product bound used
by the actual least-factor search. Only positive B and D^N are cancelled. -/
theorem evaluation_bound_from_cross (S T N j D R A B P Q : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] lt j N)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B) (hDR : Γ ⊢[PRAAx] le D R)
    (hz : Γ ⊢[PRAAx] bounded (entry S j) R)
    (hErrors : Γ ⊢[PRAAx] crossErrors (scaledCoefficients S N D) (scaledCoefficients T N D) N A B (pw D N))
    (hCondition : Γ ⊢[PRAAx] sourceCondition N D R A B P Q) : Γ ⊢[PRAAx]
    GaussianProductNorm.evaluationBound T (entry S j) N P Q D := by
  have budget := lifted_source_budget N D R A B P Q (pw D N) hN hCondition
  let K := (B*pw D N)*(B*pw D N)
  have left : Γ ⊢[PRAAx] pw (Q*Q) N*(K*normSq (evaluate (coefficients T N) (entry S j))) ≐
      K*(pw (Q*Q) N*normSq (evaluate (coefficients T N) (entry S j))) := by ipra_ring
  have middle : Γ ⊢[PRAAx] pw (Q*Q) N*((D*N*pw R (pred N)*(A*pw D N))*(D*N*pw R (pred N)*(A*pw D N))) ≐
      (pw Q N*(D*N*pw R (pred N)*(A*pw D N)))*(pw Q N*(D*N*pw R (pred N)*(A*pw D N))) := by
    apply deriveNat; ipra_simps; rw [natEq (GaussianProductStability.power_product Q Q N)]; ipra_simps; ring
  have right : Γ ⊢[PRAAx] (pw P N*B*pw D N*pw D N)*(pw P N*B*pw D N*pw D N) ≐ K*(pw (P*P) N*pw (D*D) N) := by
    apply deriveNat; unfold K; ipra_simps
    rw [natEq (GaussianProductStability.power_product P P N),natEq (GaussianProductStability.power_product D D N)]; ipra_simps; ring
  exact RationalValueBounds.positive_cancel
    (GaussianProductNorm.square_positive _ (GaussianRationalHorner.positive_product B (pw D N) hB
      (GaussianRationalRootProduct.common_denominator_positive D N hD)))
    (le_trans (le_congr left middle (le_mul_mono (le_refl (pw (Q*Q) N)) (cleared_evaluation_bound S T N j D R A B hj hD hDR hz hErrors)))
      (le_congr (.eqRefl _) right (le_mul_mono budget budget)))

/-! Original comparisons on the actual normalized rational coefficient list. -/

def coefficientBounds (S T N D A B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ GaussianRationalMetric.distanceBounded
    (entry (GaussianRationalRootProduct.rationalCoefficients (Syn.shift T) (Syn.shift N) (Syn.shift D)) (succ (var 0)))
    (entry (GaussianRationalRootProduct.rationalCoefficients (Syn.shift S) (Syn.shift N) (Syn.shift D)) (succ (var 0)))
    (Syn.shift A) (Syn.shift B))

ipra_subst coefficientBounds [Syn.subst_shift, Syn.shift_subst]

theorem coefficient_bound_at (S T N D A B j : PTm n)
    (h : Γ ⊢[PRAAx] coefficientBounds S T N D A B) (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx]
    GaussianRationalMetric.distanceBounded
      (entry (GaussianRationalRootProduct.rationalCoefficients T N D) (succ j))
      (entry (GaussianRationalRootProduct.rationalCoefficients S N D) (succ j)) A B :=
  .impE (show Γ ⊢[PRAAx] lt j N ⟶ GaussianRationalMetric.distanceBounded
      (entry (GaussianRationalRootProduct.rationalCoefficients T N D) (succ j))
      (entry (GaussianRationalRootProduct.rationalCoefficients S N D) (succ j)) A B by
    ipra_simpa_inst [coefficientBounds,Fm.subst_imp,subst_lt,GaussianRationalMetric.subst_distanceBounded,
      subst_entry,GaussianRationalRootProduct.subst_rationalCoefficients,ConciseIPRA.PTm.subst_succ] using Prf.allE j h) hj

/-- Independent normalized component denominators are retained by their
proved representations; no raw coefficient-bound premise is substituted. -/
theorem original_coefficient_cross (S T N D A B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] coefficientBounds S T N D A B) : Γ ⊢[PRAAx]
    crossErrors (scaledCoefficients S N D) (scaledCoefficients T N D) N A B (pw D N) := by
  ipra_enter [hin] with [d := hD, b := hB, bounds := h] using [subst_le, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, subst_coefficientBounds]
  let s : PTm n → PTm (n+1) := Syn.shift; let Δ := lt (var 0) (s N) :: Γ.map Fm.shift
  have index : Δ ⊢[PRAAx] lt (succ (var 0)) (succ (s N)) := (succ_monus_succ (succ (var 0)) (s N)).eqTrans Prf.hyp0
  simpa only [Δ,s,Syn.shift,GaussianRationalHorner.subst_scaledCoefficients,subst_ap2,
    GaussianRationalRootProduct.commonDenominator] using
    (GaussianRationalMetric.bounded_difference_iff _ _ _ _ _ _ _
      (GaussianRationalRootProduct.common_denominator_positive (s D) (s N) d) b
      (GaussianRationalHorner.coefficient_representation_at _ _ _ (succ (var 0))
        (GaussianRationalHorner.normalized_coefficients_represent (s T) (s N) (s D) d)
        (lt_congr (.eqRefl _) (GaussianRationalHorner.scaled_coefficients_length _ _ _).eqSymm index))
      (GaussianRationalHorner.coefficient_representation_at _ _ _ (succ (var 0))
        (GaussianRationalHorner.normalized_coefficients_represent (s S) (s N) (s D) d)
        (lt_congr (.eqRefl _) (GaussianRationalHorner.scaled_coefficients_length _ _ _).eqSymm index))).iffMp
      (coefficient_bound_at _ _ _ _ _ _ (var 0) bounds Prf.hyp0)

theorem cross_errors_reverse (F G N A B E : PTm n) (h : Γ ⊢[PRAAx] crossErrors F G N A B E) :
    Γ ⊢[PRAAx] crossErrors G F N A B E := by
  ipra_enter [hin] with [errors := h] using [GaussianPolynomialScaling.subst_crossErrors]
  exact le_congr (congrMul (.eqRefl _) (GaussianProductStability.difference_norm_symmetric _ _))
    (.eqRefl _) (GaussianPolynomialScaling.cross_error_at _ _ _ _ _ _ (var 0) errors Prf.hyp0)

def basicInput (S T N D R A B P Q : PTm n) : Fm PTm n :=
  le one N ⋏ (le one D ⋏ (le one B ⋏ (le one Q ⋏ (le D R ⋏
    (length S ≐ N ⋏ (length T ≐ N ⋏ sourceCondition N D R A B P Q))))))

ipra_subst basicInput

theorem reverse_basic (S T N D R A B P Q : PTm n) (h : Γ ⊢[PRAAx] basicInput S T N D R A B P Q) :
    Γ ⊢[PRAAx] basicInput T S N D R A B P Q :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₂.andE₁
    (.andI h.andE₂.andE₂.andE₂.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
      (.andI h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))))))

def clearedCover (S T D P Q : PTm n) : Fm PTm n := Foundations.FiniteHausdorff.cover
  GaussianProductStability.squaredDistanceF S T ((P*D)*(P*D)) Q
def clearedClose (S T D P Q : PTm n) : Fm PTm n := Foundations.FiniteHausdorff.close
  GaussianProductStability.squaredDistanceF S T ((P*D)*(P*D)) Q

theorem directed_hit (S T N D R A B P Q i : PTm n)
    (h : Γ ⊢[PRAAx] basicInput S T N D R A B P Q)
    (hPoints : Γ ⊢[PRAAx] GaussianProductStability.pointsBounded S N R)
    (hErrors : Γ ⊢[PRAAx] crossErrors (scaledCoefficients S N D) (scaledCoefficients T N D) N A B (pw D N))
    (hi : Γ ⊢[PRAAx] lt i (length S)) : Γ ⊢[PRAAx]
    Foundations.FiniteHausdorff.hit GaussianProductStability.squaredDistanceF (entry S i) T ((P*D)*(P*D)) Q :=
  let index := lt_congr (.eqRefl _) h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ hi
  let eval := evaluation_bound_from_cross S T N i D R A B P Q h.andE₁ index h.andE₂.andE₁ h.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₂.andE₁ (GaussianProductStability.point_bound S N R i hPoints index) hErrors
    h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  Foundations.FiniteHausdorff.hit_intro _ _ _ _ _ (GaussianProductNorm.selected T (entry S i) N P Q D)
    (lt_congr (.eqRefl _) h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.eqSymm (GaussianProductNorm.selected_range _ _ _ _ _ _ h.andE₁ eval))
    (le_congr (GaussianProductStability.squared_distance_at _ _ _).eqSymm (by ipra_ring)
      (GaussianProductNorm.selected_squared_distance T (entry S i) N P Q D h.andE₁ eval))

theorem directed_cover (S T N D R A B P Q : PTm n)
    (h : Γ ⊢[PRAAx] basicInput S T N D R A B P Q)
    (hPoints : Γ ⊢[PRAAx] GaussianProductStability.pointsBounded S N R)
    (hErrors : Γ ⊢[PRAAx] crossErrors (scaledCoefficients S N D) (scaledCoefficients T N D) N A B (pw D N)) :
    Γ ⊢[PRAAx] clearedCover S T D P Q := by
  ipra_enter [hin] with [input := h, points := hPoints, errors := hErrors] using [subst_basicInput,
    GaussianProductStability.subst_pointsBounded, GaussianPolynomialScaling.subst_crossErrors,
    GaussianRationalHorner.subst_scaledCoefficients, subst_ap2]
  simpa only [Foundations.FiniteHausdorff.hit,Syn.shift,subst_entry,PTm.subst_mul,
    Syn.subst_var,Syn.shift_var,Fin.succ_zero_eq_one] using
    directed_hit _ _ _ _ _ _ _ _ _ (var 0) input points errors Prf.hyp0

def stabilityInput (S T N D R A B P Q : PTm n) : Fm PTm n :=
  basicInput S T N D R A B P Q ⋏
    (GaussianProductStability.pointsBounded S N R ⋏
      (GaussianProductStability.pointsBounded T N R ⋏ coefficientBounds S T N D A B))

ipra_subst stabilityInput

/-- The full common-D source lemma: actual normalized coefficient bounds
give both covers with the exact source constant, including P=0 and repeats. -/
theorem product_stability (S T N D R A B P Q : PTm n)
    (h : Γ ⊢[PRAAx] stabilityInput S T N D R A B P Q) : Γ ⊢[PRAAx] clearedClose S T D P Q :=
  let errors := original_coefficient_cross S T N D A B h.andE₁.andE₂.andE₁ h.andE₁.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂
  .andI (directed_cover S T N D R A B P Q h.andE₁ h.andE₂.andE₁ errors)
    (directed_cover T S N D R A B P Q (reverse_basic S T N D R A B P Q h.andE₁) h.andE₂.andE₂.andE₁
      (cross_errors_reverse _ _ _ _ _ _ errors))

def checker (S T D P Q : PTm n) : PTm n := Foundations.FiniteQueryDemand.apply4
  (Foundations.FiniteHausdorff.closeF GaussianProductStability.squaredDistanceF) S T ((P*D)*(P*D)) Q

theorem checker_reflection (S T D P Q : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (checker S T D P Q ≐ one) (clearedClose S T D P Q) :=
  Foundations.FiniteHausdorff.close_reflection _ _ _ _ _

theorem checker_accepts (S T N D R A B P Q : PTm n)
    (h : Γ ⊢[PRAAx] stabilityInput S T N D R A B P Q) : Γ ⊢[PRAAx] checker S T D P Q ≐ one :=
  (checker_reflection S T D P Q).iffMpr (product_stability S T N D R A B P Q h)

/-- The existing actual nearest-index program returns an original target
entry with the exact denominator-cleared rational distance bound. -/
theorem nearest_certificate (S T N D R A B P Q i : PTm n)
    (h : Γ ⊢[PRAAx] stabilityInput S T N D R A B P Q) (hi : Γ ⊢[PRAAx] lt i (length S)) :
    Γ ⊢[PRAAx] lt (GaussianProductStability.nearest S T i Q) (length T) ⋏
      le ((Q*Q)*normSq (sub (entry S i) (entry T (GaussianProductStability.nearest S T i Q)))) ((P*P)*(D*D)) :=
  let spec := Foundations.FiniteHausdorff.nearest_spec GaussianProductStability.squaredDistanceF (entry S i) T Q
    (le_congr (.eqRefl _) h.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.eqSymm h.andE₁.andE₁)
  .andI spec.andE₁ (le_congr (GaussianProductStability.squared_distance_at _ _ _) (by ipra_ring)
    (le_congr spec.andE₂.eqSymm (.eqRefl _) (Foundations.FiniteHausdorff.minimum_of_hit GaussianProductStability.squaredDistanceF
      (Foundations.FiniteHausdorff.cover_at GaussianProductStability.squaredDistanceF
        (product_stability S T N D R A B P Q h).andE₁ hi))))

/-- The same returned index has its literal normalized Gaussian-rational
distance bounded by P/Q, not just an unconnected raw integer comparison. -/
theorem nearest_rational_certificate (S T N D R A B P Q i : PTm n)
    (h : Γ ⊢[PRAAx] stabilityInput S T N D R A B P Q) (hi : Γ ⊢[PRAAx] lt i (length S)) :
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded
      (GaussianRationalHorner.ofGaussian (entry S i) D)
      (GaussianRationalHorner.ofGaussian (entry T (GaussianProductStability.nearest S T i Q)) D) P Q :=
  let d := h.andE₁.andE₂.andE₁
  (GaussianRationalMetric.bounded_difference_iff _ _ _ _ _ _ _ d h.andE₁.andE₂.andE₂.andE₂.andE₁
    (GaussianRationalHorner.ofGaussian_represents _ _ d)
    (GaussianRationalHorner.ofGaussian_represents _ _ d)).iffMpr
    (nearest_certificate S T N D R A B P Q i h hi).andE₂

theorem zero_tolerance_root (S T N D R A B Q i : PTm n)
    (h : Γ ⊢[PRAAx] stabilityInput S T N D R A B zero Q) (hi : Γ ⊢[PRAAx] lt i (length S)) :
    Γ ⊢[PRAAx] equal (entry S i) (entry T (GaussianProductStability.nearest S T i Q)) :=
  GaussianProductNorm.equal_of_difference_norm_zero _ _ (eq_zero_of_succ_mul
    ((congrMul ((eq_add_of_le (GaussianProductNorm.square_positive Q h.andE₁.andE₂.andE₂.andE₂.andE₁)).eqTrans
        (by ipra_ring : Γ ⊢[PRAAx] one + monus (Q*Q) one ≐ succ (monus (Q*Q) one))) (.eqRefl _)).eqSymm.eqTrans
      (le_antisymm (le_congr (.eqRefl _) ((congrMul (zero_mul zero) (.eqRefl _)).eqTrans (zero_mul _))
        (nearest_certificate S T N D R A B zero Q i h hi).andE₂) (zero_le _))))

/-! Closed source-level and program endpoints, with all nine parameters
including the degree and every denominator quantified internally. -/

theorem normalized_coefficient_errors_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (le one (var 3) ⟶ le one (var 5) ⟶ coefficientBounds (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) ⟶
      crossErrors (scaledCoefficients (var 0) (var 2) (var 3)) (scaledCoefficients (var 1) (var 2) (var 3))
        (var 2) (var 4) (var 5) (pw (var 3) (var 2))) :=
  closeUniv 6 (.impI (.impI (.impI (original_coefficient_cross _ _ _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))

theorem common_denominator_product_stability_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (stabilityInput (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) ⟶
      clearedClose (var 0) (var 1) (var 3) (var 7) (var 8)) :=
  closeUniv 9 (.impI (product_stability _ _ _ _ _ _ _ _ _ Prf.hyp0))

theorem common_denominator_checker_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (stabilityInput (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) ⟶
      checker (var 0) (var 1) (var 3) (var 7) (var 8) ≐ one) :=
  closeUniv 9 (.impI (checker_accepts _ _ _ _ _ _ _ _ _ Prf.hyp0))

theorem nearest_root_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
    (stabilityInput (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) ⟶
      lt (var 9) (length (var 0)) ⟶
      (lt (GaussianProductStability.nearest (var 0) (var 1) (var 9) (var 8)) (length (var 1)) ⋏
        le ((var 8*var 8)*normSq (sub (entry (var 0) (var 9))
          (entry (var 1) (GaussianProductStability.nearest (var 0) (var 1) (var 9) (var 8)))))
          ((var 7*var 7)*(var 3*var 3)))) :=
  closeUniv 10 (.impI (.impI (nearest_certificate _ _ _ _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

theorem nearest_rational_root_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
    (stabilityInput (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) ⟶
      lt (var 9) (length (var 0)) ⟶ GaussianRationalMetric.distanceBounded
        (GaussianRationalHorner.ofGaussian (entry (var 0) (var 9)) (var 3))
        (GaussianRationalHorner.ofGaussian (entry (var 1)
          (GaussianProductStability.nearest (var 0) (var 1) (var 9) (var 8))) (var 3)) (var 7) (var 8)) :=
  closeUniv 10 (.impI (.impI (nearest_rational_certificate _ _ _ _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

theorem zero_tolerance_root_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (stabilityInput (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) zero (var 7) ⟶
      lt (var 8) (length (var 0)) ⟶ equal (entry (var 0) (var 8))
        (entry (var 1) (GaussianProductStability.nearest (var 0) (var 1) (var 8) (var 7)))) :=
  closeUniv 9 (.impI (.impI (zero_tolerance_root _ _ _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

theorem close_checker_reflection_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (Fm.iff (checker (var 0) (var 1) (var 2) (var 3) (var 4) ≐ one)
      (clearedClose (var 0) (var 1) (var 2) (var 3) (var 4))) :=
  closeUniv 5 (checker_reflection _ _ _ _ _)

end LeanProofs.IPRA.Analysis.GaussianRationalProductStability
