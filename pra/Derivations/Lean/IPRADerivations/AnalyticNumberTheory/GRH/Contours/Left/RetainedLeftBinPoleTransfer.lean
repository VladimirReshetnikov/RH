import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinNormalizedQuery
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskChart
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalExteriorClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorDerivativeTail
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRadialStep
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-! Return the reciprocal of a literal omitted pole from the marked-bin
affine logarithm, with its physical radius and deficit sign. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinPoleTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul qmul_canonical)
open GaussianRationalMetric (bounded qsub qnegative subst_qnegative qsub_canonical subst_bounded)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical bounded_product bounded_product_one_left bounded_product_one_right bound_congr)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower inverse_bound lower_congr)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_commutative)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianReconstructionRoots (difference_chain)
open CountedDiskMercatorNormalization (affine)
open CountedDiskMercatorDerivativeTail (exactFactor)
open CountedDiskMercatorRadialStep (affine_lower)
open RetainedHorizontalCostDiskMask (radiusNumerator radiusDenominator)
open RetainedHorizontalSelectedDiskChart (selectedRadius)
open RetainedCenteredRadiusMark (radiusMarkAt distanceSquareAt radiusSquareAt)
open RetainedLeftBinMask (diskBit)
open RetainedLeftBinLogSlopes
  (slopesAt commonDenominatorAt common_denominator_at_two slopes_at_bounded displacementAt outside_slope_inverse_at)
open RetainedLeftBinNormalizedQuery (normalizedQueryAt query_bound_at)
open RetainedHorizontalExteriorClearance (pole_lower_of_center outside_center_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem radius_numerator_positive (R a : PTm n) : Γ ⊢[PRAAx] le one (radiusNumerator R a) :=
  le_add_left _ _

private theorem radius_denominator_positive (R : PTm n) : Γ ⊢[PRAAx] le one (radiusDenominator R) := by
  ipra_pos using [radiusDenominator]

/-- Rescale the exact normalized displacement back to the original
physical difference. -/
theorem physical_difference (c R p r : PTm n) :
    let a := radiusMarkAt c R
    let ρ := selectedRadius R a
    Γ ⊢[PRAAx] qmul ρ (qadd (normalizedQueryAt c R p) (displacementAt c R a r)) ≐ qsub p r := by
  intro a ρ
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let u := radiusPoint B A
  let z := normalizedQueryAt c R p
  let v := displacementAt c R a r
  have inv : Γ ⊢[PRAAx] qmul ρ u ≐ qone :=
    (qmul_commutative ρ u).eqTrans (inverse_radius A B (radius_numerator_positive R a) (radius_denominator_positive R))
  have z' : Γ ⊢[PRAAx] qmul ρ z ≐ qsub p c := qmul_roundtrip ρ u (qsub p c) inv (qsub_canonical p c)
  have v' : Γ ⊢[PRAAx] qmul ρ v ≐ qsub c r := qmul_roundtrip ρ u (qsub c r) inv (qsub_canonical c r)
  exact (qmul_add ρ z v).eqTrans ((qadd_congr z' v').eqTrans (difference_chain p c r))

private theorem slope_read_bound (c R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let D := commonDenominatorAt c R
    Γ ⊢[PRAAx] bounded (entry (slopesAt c R) i) (pred D) D := by
  let S := slopesAt c R
  let D := commonDenominatorAt c R
  have read : Γ ⊢[PRAAx] lt i (length R) ⟶ bounded (entry S i) (pred D) D := by
    simpa only [Fm.subst_imp,subst_lt,subst_bounded,subst_entry,PTm.subst_pred,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift] using (slopes_at_bounded (Γ := Γ) c R).allE i
  exact read.impE hi

/-- A live omitted occurrence gives its original reciprocal after the
one inverse-radius scaling of the affine logarithmic term. -/
theorem outside_reciprocal_at (c R p i H : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hm : Γ ⊢[PRAAx] diskBit R c (radiusMarkAt c R) (entry R i) ≐ zero)
    (hz : Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) one one)
    (hH : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] lower (qsub p (entry R i)) one H) :
    let a := radiusMarkAt c R
    let s := entry (slopesAt c R) i
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a))
      (exactFactor s z) ≐ reciprocal (qsub p (entry R i)) := by
  intro a s z
  let r := entry R i
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let ρ := selectedRadius R a
  let u := radiusPoint B A
  let v := displacementAt c R a r
  let f := affine s z
  let t := reciprocal f
  let w := qsub p r
  let k := qmul u (qmul s t)
  let D := commonDenominatorAt c R
  have rad : Γ ⊢[PRAAx] qmul ρ u ≐ qone :=
    (qmul_commutative ρ u).eqTrans (inverse_radius A B (radius_numerator_positive R a) (radius_denominator_positive R))
  have vs : Γ ⊢[PRAAx] qmul v s ≐ qone := outside_slope_inverse_at c R i hi hm
  have fac : Γ ⊢[PRAAx] qmul (qadd z v) s ≐ f :=
    (qmul_commutative _ _).eqTrans
      ((qmul_add s z v).eqTrans
        ((qadd_congr (.eqRefl _) ((qmul_commutative s v).eqTrans vs)).eqTrans (qadd_commutative _ _)))
  have hD := common_denominator_at_two (Γ := Γ) c R
  have inv : Γ ⊢[PRAAx] qmul f t ≐ qone :=
    reciprocal_identity_of_lower f one D (le_refl one) (by ipra_pos)
      (affine_lower s z D hD (slope_read_bound c R i hi) hz)
  have affineCancellation : Γ ⊢[PRAAx] qmul (qadd z v) (qmul s t) ≐ qone :=
    (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr fac (.eqRefl _)).eqTrans inv)
  have cancellation : Γ ⊢[PRAAx] qmul w k ≐ qone :=
    (qmul_congr (physical_difference c R p r).eqSymm (.eqRefl _)).eqTrans
      ((qmul_shuffle ρ (qadd z v) u (qmul s t)).eqTrans
        ((qmul_congr rad affineCancellation).eqTrans (qmul_one_right qone qone_canonical)))
  have wi := reciprocal_identity_of_lower w one H (le_refl one) hH hd
  exact (qmul_one_right k (qmul_canonical _ _)).eqSymm.eqTrans
    ((qmul_congr (.eqRefl k) wi.eqSymm).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr ((qmul_commutative k w).eqTrans cancellation) (.eqRefl _)).eqTrans
          ((qmul_commutative _ _).eqTrans (qmul_one_right _ (reciprocal_canonical w))))))

/-- The deficit derivative has the negative of the same physical
reciprocal, with no change of contour direction or pole code. -/
theorem outside_deficit_reciprocal_at (c R p i H : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hm : Γ ⊢[PRAAx] diskBit R c (radiusMarkAt c R) (entry R i) ≐ zero)
    (hz : Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) one one)
    (hH : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] lower (qsub p (entry R i)) one H) :
    let a := radiusMarkAt c R
    let s := entry (slopesAt c R) i
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a))
      (qnegative (exactFactor s z)) ≐ qnegative (reciprocal (qsub p (entry R i))) := by
  intro a s z
  let u := radiusPoint (radiusDenominator R) (radiusNumerator R a)
  let w := qsub p (entry R i)
  let t := exactFactor s z
  have h := outside_reciprocal_at c R p i H hi hm hz hH hd
  have commute : Γ ⊢[PRAAx] qnegative (qmul t u) ≐ qnegative (reciprocal w) := by
    ipra_congr (qnegative (var 0) : PTm 1) with [(qmul_commutative t u).eqTrans h] using [subst_qnegative]
  exact (qmul_commutative u (qnegative t)).eqTrans
    ((GaussianInverseBinomialRows.negative_product t u).eqSymm.eqTrans commute)

/-- The actual displacement bound and the original omitted bit pay the
physical clearance and the derivative's normalized disk simultaneously. -/
theorem outside_deficit_reciprocal_from_bin_at (c R p i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hm : Γ ⊢[PRAAx] diskBit R c (radiusMarkAt c R) (entry R i) ≐ zero)
    (hp : Γ ⊢[PRAAx] bounded (qsub p c) (num 233) (num 128)) :
    let a := radiusMarkAt c R
    let s := entry (slopesAt c R) i
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a))
      (qnegative (exactFactor s z)) ≐ qnegative (reciprocal (qsub p (entry R i))) := by
  intro a s z
  let r := entry R i
  let D := distanceSquareAt c R r
  let S := radiusSquareAt c R a r
  have side : Γ ⊢[PRAAx] le S D := by
    ipra_rcases lt_or_le D S as hlt | hle with [hm]
    · exact succ_ne_zero' _ (((lt_bit_one_iff D S).iffMpr hlt).eqSymm.eqTrans hm)
    · exact hle
  have hz : Γ ⊢[PRAAx] bounded z one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono z (num 19) (num 20) one one (by ipra_pos) (le_refl one)
      (by ipra_le!) (query_bound_at c R p hp)
  have hd := pole_lower_of_center c p r hp (outside_center_lower c R a r side)
  exact outside_deficit_reciprocal_at c R p i (num 10) hi hm hz (by ipra_pos) hd

private theorem normalized_factor_bound (c R p i d : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length R)) (hd : Γ ⊢[PRAAx] le two d)
    (hz : Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) (pred d) d) :
    Γ ⊢[PRAAx] bounded (exactFactor (entry (slopesAt c R) i) (normalizedQueryAt c R p)) d one := by
  let s := entry (slopesAt c R) i
  let z := normalizedQueryAt c R p
  let D := commonDenominatorAt c R
  let f := affine s z
  have hD2 := common_denominator_at_two (Γ := Γ) c R
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos
  have hs : Γ ⊢[PRAAx] bounded s one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono s (pred D) D one one hD (le_refl one)
      (by ipra_le! with [Common.pos_of_one_le hD]) (slope_read_bound c R i hi)
  have e : Γ ⊢[PRAAx] affine z s ≐ f := qadd_congr (.eqRefl _) (qmul_commutative z s)
  have lowerF : Γ ⊢[PRAAx] lower f one d := lower_congr e (.eqRefl _) (.eqRefl _) (affine_lower z s d hd hz hs)
  exact bound_congr (.eqRefl _) (one_mul d) (.eqRefl _)
    (bounded_product_one_left (le_refl one) hs (inverse_bound f one d (le_refl one) (by ipra_pos) lowerF))

/-- Reflected selected terms, as well as omitted terms, have a common
pointwise bound after returning to physical coordinates. -/
theorem physical_factor_bound (c R p i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hz : Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) (num 19) (num 20)) :
    let a := radiusMarkAt c R
    let s := entry (slopesAt c R) i
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a)) (exactFactor s z)) (num 20) one := by
  intro a s z
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let u := radiusPoint B A
  have hA := radius_numerator_positive (Γ := Γ) R a
  have hq : Γ ⊢[PRAAx] bounded z (pred (num 20)) (num 20) :=
    bound_congr (.eqRefl _) (pred_succ (num 19)).eqSymm (.eqRefl _) hz
  have part := normalized_factor_bound c R p i (num 20) hi (by ipra_le!) hq
  have unit : Γ ⊢[PRAAx] bounded u one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono u B A one one hA (le_refl one)
      (by ipra_le! using [A, B, radiusNumerator, radiusDenominator]) (radius_bounded B A hA)
  exact bound_congr (.eqRefl _) (one_mul (num 20)) (.eqRefl _) (bounded_product_one_left (le_refl one) unit part)

/-- The original physical bin displacement gives the sharper rational
normalized radius used by the ten-unit reflected correction. -/
theorem sharp_query_bound (c R p : PTm n)
    (hp : Γ ⊢[PRAAx] bounded (qsub p c) (num 233) (num 128)) :
    Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) (num 18) (num 19) := by
  let a := radiusMarkAt c R
  let A := radiusNumerator R a
  let B := radiusDenominator R
  have hA := radius_numerator_positive (Γ := Γ) R a
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (by ipra_pos) (by ipra_pos) (by ipra_le! using [A, B, radiusNumerator, radiusDenominator])
    (bounded_product _ _ _ _ _ _ hA (by ipra_pos) (radius_bounded B A hA) hp)

/-- Every reflected factor on the literal left query has physical
magnitude at most ten, as in the original local derivative estimate. -/
theorem physical_factor_bound_sharp (c R p i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hp : Γ ⊢[PRAAx] bounded (qsub p c) (num 233) (num 128)) :
    let a := radiusMarkAt c R
    let s := entry (slopesAt c R) i
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a)) (exactFactor s z)) (num 10) one := by
  intro a s z
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let u := radiusPoint B A
  let f := qmul u (exactFactor s z)
  have h19 : Γ ⊢[PRAAx] le one (num 19 : PTm n) := by ipra_pos
  have hA := radius_numerator_positive (Γ := Γ) R a
  have scale : Γ ⊢[PRAAx] bounded u (num 10) (num 19) :=
    GaussianCoefficientNameBounds.bounded_radius_mono u B A (num 10) (num 19) hA h19
      (by ipra_le! using [A, B, radiusNumerator, radiusDenominator]) (radius_bounded B A hA)
  have normQuery : Γ ⊢[PRAAx] bounded z (pred (num 19)) (num 19) :=
    bound_congr (.eqRefl _) (pred_succ (num 18)).eqSymm (.eqRefl _) (sharp_query_bound c R p hp)
  have pay := bounded_product_one_right h19 scale (normalized_factor_bound c R p i (num 19) hi (by ipra_le!) normQuery)
  exact GaussianCoefficientNameBounds.bounded_radius_mono f _ _ (num 10) one h19 (le_refl one) (by ipra_le!) pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinPoleTransfer
