import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFractionalVertexAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorValueLipschitz
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelGridMesh

/-! The common report grid gives a uniform cap on strict right-hand
Dirichlet samples and a Lipschitz comparison to the original center
at real part one. The constants depend only on the modulus and chart. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNearOneVertex

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product canonical_pair)
open RationalNormalForm (normalize_well_formed)
open GaussianRationalMetric (bounded distanceBounded qsub_represents bounded_of_same_denominator)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_triangle_same)
open GaussianRationalReciprocal (bound_congr)
open GaussianNameEquivalence (cross_diagonal_at)
open ComplexLogarithmRemainder (code normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_sub im_sub)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents centered_vertex_inner_disk)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterFractionalLogName (nameF data)
open RetainedReportVertexAgreement (equivalent_inner_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem admitted (q o J S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le S i) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q o J (centeredVertex J S H i j) := by
  have left := le_trans hi (le_congr (one_mul i) (.eqRefl _)
    (mul_le_mul_right i (Common.one_le_succ (num 31))))
  have ord := le_congr (.eqRefl _) (congrMul (.eqRefl _) (mul_comm S H)) hj
  exact .andI (Common.pos_of_one_le hq) (.andI ho (.andI
    (canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS))
    (equivalent_inner_radius J _ (centered_vertex_inner_disk J S H i j hS left hr ord hH))))

/-- The upper bound does not depend on the abscissa, grid denominator,
character ordinal, ordinate, or sample precision within this chart. -/
theorem fractional_bound (s q o J S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] lt S i) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] bounded (ap2 nameF s (data q o i S j (S*H) S zero)) (two+RetainedTaylorUniformValueBound.cap q J) one := by
  have cap := RetainedTaylorUniformValueBound.name_bound s q o J _ (admitted q o J S H i j hq ho hS (le_of_lt hi) hr hj hH)
  have same := cross_diagonal_at s (RetainedFractionalVertexAgreement.cross_agreement q o J i S H j hq ho hS hi hr hj hH)
  have near := GaussianRationalDistanceOrder.distance_radius_mono_den (le_refl one) (unit_positive s)
    (distance_symmetric _ _ _ _ (unit_positive s) same)
  exact bound_congr (.eqRefl _) (by ipra_ring) (one_mul one)
    (GaussianReconstructionRoots.norm_from_distance _ _ two one _ one (le_refl one) (le_refl one) near cap)

/-- The horizontal numerator increment gives its literal Euclidean
length when both vertices are on the same original report mesh. -/
theorem abscissa_distance (J S H i j δ : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (centeredVertex J S H (i+δ) j) (centeredVertex J S H i j) δ S := by
  let a := vertexNumerator J S H (i+δ) j
  let b := vertexNumerator J S H i j
  let r := code (ZT.ofNat δ) (ZT.ofNat zero)
  have xy := qsub_represents _ _ a b S hS (centered_vertex_represents J S H (i+δ) j hS)
    (centered_vertex_represents J S H i j hS)
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub a b) r := by
    apply equal_of_values
    · rw [re_sub]
      dsimp only [a,b,r,vertexNumerator]
      rw [eval_re_code,eval_re_code,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
    · rw [im_sub]
      dsimp only [a,b,r,vertexNumerator]
      rw [eval_im_code,eval_im_code,eval_im_code]
      simp [ZT.toZ,ZT.ofNat,Q.mk_zero]
  have norm : Γ ⊢[PRAAx] normSq r ≐ δ*δ := by
    apply deriveNat
    dsimp only [r]
    rw [normSq_code (Γ := Γ)]
    simp [ZT.toZ,ZT.ofNat,Q.mk_mul,pow_two]
  exact bounded_of_same_denominator hS xy
    (le_congr ((GaussianRootAlgebra.normSq_equal eq).eqTrans norm).eqSymm (.eqRefl _) (le_refl _))

/-- Compare the actual fractional Dirichlet value at 1+1/E and the
original Taylor value at real part one and the same ordinate. The
original report mesh S and the real step denominator E are independent. -/
theorem shifted_to_center (s q o J S H j E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hE : Γ ⊢[PRAAx] le one E) (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hs : Γ ⊢[PRAAx] le (two*E) (unit s)) :
    let T := S*E
    let y := data q o (T+S) T (j*E) (T*H) T zero
    let z := centeredVertex J S H S j
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF s y)
      (ap2 RetainedTaylorEvaluationName.nameF s (RetainedTaylorEvaluationName.data q o J z))
      (one+RetainedTaylorValueLipschitz.cap q J) E := by
  intro T y z
  let w := centeredVertex J T H (T+S) (j*E)
  have hT := positive_product _ _ hS hE
  have hST : Γ ⊢[PRAAx] le S T := le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S hE)
  have hi : Γ ⊢[PRAAx] lt T (T+S) := le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left T hS)
  have hr : Γ ⊢[PRAAx] le (T+S) (num 4*T) := by ipra_le sl hST + 2*sl (zero_le T)
  have hj' : Γ ⊢[PRAAx] le (j*E) (two*(T*H)) :=
    le_congr (.eqRefl _) (by dsimp only [T]; ipra_ring) (mul_le_mul_right E hj)
  have hz := admitted q o J S H S j hq ho hS (le_refl _) (le_of_eq_add (d := num 3*S) (by ipra_ring)) hj hH
  have hw := admitted q o J T H (T+S) (j*E) hq ho hT (le_of_lt hi) hr hj' hH
  have scaled := ChangedLevelGridMesh.centered_vertex_scale (Γ := Γ) J S H S j E hS hE
  have delta : Γ ⊢[PRAAx] distanceBounded w z one E :=
    distance_congr (.eqRefl _) scaled.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ S T one E hT hE (le_congr (.eqRefl _) (one_mul T).eqSymm (le_refl T))
        (abscissa_distance J T H T (j*E) S hT))
  have change := RetainedTaylorValueLipschitz.name_distance s q o J z w E hz hw hE delta
  have read := cross_diagonal_at s (RetainedFractionalVertexAgreement.cross_agreement q o J (T+S) T H (j*E)
    hq ho hT hi hr hj' hH)
  have small := distance_radius_mono _ _ two (unit s) one E (unit_positive s) hE
    (le_congr (.eqRefl _) (one_mul _).eqSymm hs) (distance_symmetric _ _ _ _ (unit_positive s) read)
  exact distance_triangle_same _ _ _ _ _ _ hE small change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNearOneVertex
