import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalSumMajorant
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Core.BinderTactics

/-! # Finite norm domination by positive real-axis Gaussian rationals -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalAxisMajorant

open_ipra
open GaussianRationalHorner (qadd qmul qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianPositiveRealArithmetic (positive positiveTerms positive_sum)
open GaussianRationalSumMajorant (majorized majorized_congr
  majorant_bound termsMajorized sum_majorized)
open GaussianRationalFiniteSum (sum sum_canonical)
open RationalGaussianEmbedding (axis axis_roundtrip axis_multiply)
open RationalGaussianRealPart (realBody real_sum embed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dominates (u q : PTm n) : Fm PTm n := axis q ⋏ majorized u (fstT q)
ipra_subst dominates

theorem dominates_congr {u v q r : PTm n} (hu : Γ ⊢[PRAAx] u ≐ v) (hq : Γ ⊢[PRAAx] q ≐ r)
    (h : Γ ⊢[PRAAx] dominates u q) : Γ ⊢[PRAAx] dominates v r :=
  .andI (RationalGaussianEmbedding.axis_congr hq h.andE₁)
    (majorized_congr hu (congrFst hq) h.andE₂)

theorem zero_dominated (q : PTm n) (h : Γ ⊢[PRAAx] positive q) :
    Γ ⊢[PRAAx] dominates qzero q :=
  .andI h.andE₁ (.andI h.andE₂
    ((GaussianRationalMetric.bounded_iff _ ComplexLogarithmRemainder.zeroCode one _ _
      (le_refl one) (RationalArgmin.denominator_positive (fstT q)) (GaussianRationalHorner.zero_represents one)).iffMpr
      (le_congr ((congrMul (.eqRefl _) (ComplexLogarithmRemainder.normSq_zero)).eqTrans (mul_zero _)).eqSymm
        (.eqRefl _) (zero_le _))))

theorem product_dominated (u v q r : PTm n)
    (hq : Γ ⊢[PRAAx] dominates u q) (hr : Γ ⊢[PRAAx] dominates v r) :
    Γ ⊢[PRAAx] dominates (qmul u v) (qmul q r) :=
  .andI (axis_multiply _ _ hq.andE₁ hr.andE₁)
    (GaussianRationalSumMajorant.majorized_congr (.eqRefl _)
      ((congrFst ((GaussianRationalSyntheticCoefficientValues.qmul_recode_right q r).eqSymm.eqTrans
        (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl q) (axis_roundtrip r hr.andE₁)))).eqTrans
        (RationalGaussianRealPart.real_product q (fstT r))).eqSymm
      (GaussianRationalSumMajorant.majorized_multiply _ _ _ _ hq.andE₂ hr.andE₂))

def pad (q A D : PTm n) : PTm n :=
  qadd q (RationalGaussianEmbedding.embed (GaussianEuclideanDistanceName.fraction A D))
ipra_subst pad

private theorem radius_point_bounds (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded (RationalGaussianEmbedding.embed (GaussianEuclideanDistanceName.fraction A D)) A D :=
  (GaussianRationalMetric.bounded_iff _ _ _ _ _ hD hD
    (RationalGaussianEmbedding.embed_from_representation _ _ D
      (GaussianEuclideanDistanceName.fraction_represents A D hD))).iffMpr
    (le_congr (congrMul (.eqRefl _) (GaussianDominantPairAlgebra.radius_numerator_norm A)).eqSymm
      (by ipra_ring) (le_refl _))

theorem pad_distance (q A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded (pad q A D) q A D :=
  let z := RationalGaussianEmbedding.embed (GaussianEuclideanDistanceName.fraction A D)
  bound_congr ((GaussianRationalSyntheticCoefficientValues.qadd_sub_recode q z).eqTrans
    (GaussianTranslatedNonconstant.recode_eq z (RationalGaussianEmbedding.embed_canonical _))).eqSymm
    (.eqRefl _) (.eqRefl _) (radius_point_bounds A D hD)

theorem pad_representation (q A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.sign (fstT q)) :
    let r := fstT q
    let C := GaussianPositiveRealArithmetic.numerator r
    let E := RationalSupMetric.denominatorOf r
    Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (pad q A D)) (ZT.ofNat (C*D+A*E)) (E*D) := by
  intro r C E
  let f := GaussianEuclideanDistanceName.fraction A D
  let b := RationalGaussianEmbedding.embed f
  apply GaussianRationalHorner.scalar_congr (RationalGaussianRealPart.real_add q b).eqSymm ?_ (.eqRefl _)
    (RationalRepresentations.represents_add r (fstT b) (ZT.ofNat C) (ZT.ofNat A) E D
      (GaussianPositiveRealArithmetic.natural_representation r hC)
      (GaussianRationalHorner.scalar_congr
        (fst_pair (RationalArithmetic.recode f) RationalGaussianEmbedding.scalarZero).eqSymm (.eqRefl _) (.eqRefl _)
        (RationalGaussianEmbedding.scalar_recode_represents f _ D
          (GaussianEuclideanDistanceName.fraction_represents A D hD))))
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul]

/-- Paying a sampling error adds its nonnegative radius to the scalar majorant. -/
theorem dominated_with_error (z w q A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] distanceBounded z w A D) (h : Γ ⊢[PRAAx] dominates w q) :
    Γ ⊢[PRAAx] dominates z (pad q A D) := by
  let r := fstT q
  let C := GaussianPositiveRealArithmetic.numerator r
  let E := RationalSupMetric.denominatorOf r
  have hE := RationalArgmin.denominator_positive (Γ := Γ) r
  have hED := positive_product E D hE hD
  have rep := pad_representation q A D hD h.andE₂.andE₁
  exact .andI (RationalGaussianEmbedding.axis_add _ _ h.andE₁
      (RationalGaussianEmbedding.embed_axis (GaussianEuclideanDistanceName.fraction A D)))
    (GaussianRationalSumMajorant.from_representation _ _ _ _ hED
      (GaussianRationalL1.nonnegative_of_representation _ _ _ hED rep) rep
      (bound_congr (.eqRefl _) (add_comm (A*E) (C*D)) (mul_comm D E)
        (GaussianReconstructionRoots.norm_from_distance z w A D C E hD hE near h.andE₂.andE₂)))

def rows (f g : PTm 2) (N x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ dominates (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))
ipra_subst rows [Syn.subst_shift, Syn.shift_subst]

theorem row_at (f g : PTm 2) (N x y i : PTm n) (h : Γ ⊢[PRAAx] rows f g N x y)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] dominates (inst2 f i x) (inst2 g i y) := by
  ipra_elim h at i with [hi] using [rows]

/-- A bound for the sum of real-axis majorants is a bound for the sampled sum. -/
theorem sum_bound (f g : PTm 2) (N x y A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rows f g N x y)
    (hs : Γ ⊢[PRAAx] bounded (sum g N y) A D) :
    Γ ⊢[PRAAx] bounded (sum f N x) A D := by
  have majorant : Γ ⊢[PRAAx] termsMajorized f (realBody g) N x y := by
    ipra_enter [hi] with [h] using [subst_rows]
    simpa only [realBody, inst2, subst_fstT, Syn.shift] using
      (row_at f g (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0) h hi).andE₂
  have positive : Γ ⊢[PRAAx] positiveTerms g N y := by
    ipra_enter [hi] with [h] using [subst_rows]
    have row := row_at f g (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0) h hi
    exact .andI row.andE₁ row.andE₂.andE₁
  exact majorant_bound _ _ A D hD (sum_majorized f (realBody g) N x y majorant)
    (bound_congr ((GaussianTranslatedNonconstant.recode_eq _ (sum_canonical g N y)).eqSymm.eqTrans
      ((axis_roundtrip _ (positive_sum g N y positive).andE₁).eqTrans (embed_congr (real_sum g N y))))
      (.eqRefl _) (.eqRefl _) hs)

#print axioms sum_bound

end LeanProofs.IPRA.Analysis.GaussianRationalAxisMajorant
