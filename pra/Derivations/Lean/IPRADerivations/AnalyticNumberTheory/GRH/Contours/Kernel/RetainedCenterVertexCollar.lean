import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedEulerCenterReadback

/-! A center margin at the actual regular name gives a collar of
nonvanishing stored Taylor vertices. The radius and the required
original table precision are explicit, on either side of the center. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCenterVertexCollar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_radius_mono_same distance_triangle_same)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open RetainedTaylorEvaluationName (source scheduled nameF data sample_at later_observation name_pointCN)
open RetainedEulerCenterReadback (lipschitz center)
open QuadraticRightBoxGrid (centeredVertex)
open GeneratedVertexNormSamples (values values_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Pay the initial center observation and the nearby stored vertex with
one original Taylor table. The spatial radius uses the same L that is
already present in the center margin. -/
theorem stored_collar (q o J z w E s t k : PTm n)
    (hz : Γ ⊢[PRAAx] source q o J z) (hw : Γ ⊢[PRAAx] source q o J w)
    (hE : Γ ⊢[PRAAx] le one E) (hst : Γ ⊢[PRAAx] le s t)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (pay : Γ ⊢[PRAAx] le (num 6*E) (lipschitz q J*unit s))
    (near : Γ ⊢[PRAAx] distanceBounded w z one (num 4*E))
    (margin : Γ ⊢[PRAAx] lower (ap2 nameF t (data q o J z)) (lipschitz q J) E) :
    Γ ⊢[PRAAx] lower (entry (values q J k w) (succ o)) (lipschitz q J) (num 4*E) := by
  let A := lipschitz q J
  let U := ap2 nameF t (data q o J z)
  let V := ap2 nameF s (data q o J z)
  let Z := scheduled q o J k z
  let W := scheduled q o J k w
  have h2 := positive_product _ _ Common.one_le_two hE
  have h4 := positive_product _ _ (Common.one_le_succ (num 3)) hE
  have e := GaussianNameEquivalence.point_at_later nameF (data q o J z) s t (name_pointCN q o J z hz) hst
  have f : Γ ⊢[PRAAx] distanceBounded Z V one (unit s) :=
    distance_congr (.eqRefl _) (sample_at s q o J z).eqSymm (.eqRefl _) (.eqRefl _)
      (later_observation s k q o J z hz hk)
  have close := distance_triangle_same U V Z two one (unit s) (unit_positive s) e
    (distance_symmetric Z V one (unit s) (unit_positive s) f)
  have paid := distance_radius_mono U Z (two+one) (unit s) (one*A) (two*E) (unit_positive s) h2
    (le_congr (by ipra_ring) (by dsimp only [A]; ipra_ring) pay) close
  have base := lower_after_relative_error U Z A E one hE (le_refl one) margin paid
  have move := RetainedTaylorValueLipschitz.scheduled_distance q o J k z w (num 4*E) hz hw h4 near
  have spatial : Γ ⊢[PRAAx] distanceBounded Z W (one*A) (two*(two*E)) :=
    distance_congr (.eqRefl _) (.eqRefl _) (one_mul A).eqSymm (by ipra_ring)
      (distance_radius_mono_same h4 (le_add_left (RetainedTaylorValueLipschitz.cap q J) one)
        (distance_symmetric W Z _ _ h4 move))
  have result := lower_after_relative_error Z W A (two*E) one h2 (le_refl one) base spatial
  exact lower_congr (values_succ q J k w o hw.andE₂.andE₁).eqSymm (.eqRefl _) (by ipra_ring) result

private theorem vertex_source (q o J S H i j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (GeneratedExponentTables.count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] source q o J (centeredVertex J S H i j) := by
  have top := le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm S H)) hj
  exact .andI (Common.pos_of_one_le hq) (.andI ho (.andI
    (GaussianRationalHorner.canonical_pair _ _ (RationalNormalForm.normalize_well_formed _ _ hS)
      (RationalNormalForm.normalize_well_formed _ _ hS))
    (RetainedReportVertexAgreement.equivalent_inner_radius J _
      (RightGridVertexTranslation.centered_vertex_inner_disk J S H i j hS hl hr top hH))))

/-- In the original report rectangle, every vertex to the left with
4E·(S−i)≤S retains its stored margin, at all stages paying the given floor. -/
theorem left_vertex (q o J S H i j E s t k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (GeneratedExponentTables.count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i S) (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hE : Γ ⊢[PRAAx] le one E) (hst : Γ ⊢[PRAAx] le s t)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (pay : Γ ⊢[PRAAx] le (num 6*E) (lipschitz q J*unit s))
    (band : Γ ⊢[PRAAx] le (num 4*E*monus S i) S)
    (margin : Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) E) :
    Γ ⊢[PRAAx] lower (entry (values q J k (centeredVertex J S H i j)) (succ o)) (lipschitz q J) (num 4*E) := by
  let d := monus S i
  let z := centeredVertex J S H S j
  let w := centeredVertex J S H i j
  have id : Γ ⊢[PRAAx] i+d ≐ S := (eq_add_of_le hi).eqSymm
  have short : Γ ⊢[PRAAx] le (num 4*d) S := le_trans
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (num 4*d) hE)) band
  have left : Γ ⊢[PRAAx] le S (num 32*i) := by
    have e := natEq id
    ipra_le sl short + 30*sl (zero_le i) + 2*sl (zero_le d) using linear_combination 2*e
  have top : Γ ⊢[PRAAx] le S (num 4*S) := by ipra_le 3*sl (zero_le S)
  have mid : Γ ⊢[PRAAx] le S (num 32*S) := by ipra_le 31*sl (zero_le S)
  have centerEq : Γ ⊢[PRAAx] centeredVertex J S H (i+d) j ≐ z := by
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _,.eqRefl _,.eqRefl _,id,.eqRefl _] using [ChangedLevelGridMesh.subst_centeredVertex]
  have length := RetainedNearOneVertex.abscissa_distance J S H i j d hS
  have dist := distance_symmetric z w d S hS (distance_congr centerEq (.eqRefl _) (.eqRefl _) (.eqRefl _) length)
  have h4 := positive_product _ _ (Common.one_le_succ (num 3)) hE
  exact stored_collar q o J z w E s t k (vertex_source q o J S H S j hq ho hS mid top hj hH)
    (vertex_source q o J S H i j hq ho hS left (le_trans hi top) hj hH) hE hst hk pay
    (distance_radius_mono w z d S one (num 4*E) hS h4
      (le_congr (mul_comm _ _) (one_mul _).eqSymm band) dist) margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCenterVertexCollar
