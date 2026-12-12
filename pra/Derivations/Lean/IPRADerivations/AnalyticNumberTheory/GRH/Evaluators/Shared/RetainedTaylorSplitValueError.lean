import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitValueError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentTaylorSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorCutoffTail

/-!
# The unchanged retained split clock pays its object-language value error

The leading coefficient of the actual scheduled table inherits the absolute
reciprocal-square coefficient estimate. The original split stage therefore
pays the literal Horner and listed-root error on the whole report disk.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorSplitValueError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GeneratedExponentTables (block count)
open QuarticTaylorCoefficientProgram (anchor logStage)
open QuarticTaylorBudgets (termCountFor coefficientPrecisionFor strictBinaryLength termCountFor_positive anchor_positive)
open QuadraticTaylorSplit (horizon splitStage diskCost magnitude)
open NonprincipalExponentTaylorSplit (source source_length roots)
open NonprincipalExponentCoefficient (scheduledExponentCoefficient valueTable)
open NonprincipalTaylorCoefficientProgram (coefficient body data body_at cutoff valuePrecision)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono norm_from_distance_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianTaylorSplitValueError (buffer_error errorNumerator errorDenominator error_denominator_positive)
open GaussianRationalL1 (qL1)
open GaussianPositiveRealArithmetic (numerator natural_representation)
open RationalSupMetric (denominatorOf)
open RationalArgmin (rationalLE)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coefficient_head_bound (q b t p J j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    let T := entry (block q) b
    let C := valueTable (sndT T) q (fstT T) t
    Γ ⊢[PRAAx] bounded (coefficient C one p q (anchor J) j) (pw (num 3) (num 8)) one := by
  intro T C
  let A : PTm n := pw (num 3) (num 8)
  have hrow : Γ ⊢[PRAAx] bounded (entry C (rem one q)) A one := by
    simpa only [CharacterMeanZeroTable.row_body_at] using
      GaussianPeriodicSums.row_radius_at CharacterMeanZeroTable.rowBody q C A one (rem one q)
        (CorrectedCharacterAbel.retained_original_radius q b t (Common.one_le_of_pos hq) hb)
        (Multiplicative.rem_lt' hq one)
  have eh : Γ ⊢[PRAAx] coefficient C one p q (anchor J) j ≐
      qmul (entry C (rem one q)) (NonprincipalTaylorWeightBounds.weight p (anchor J) j one) :=
    (GaussianRationalFiniteSum.sum_succ body zero (data C p q (anchor J) j)).eqTrans
      ((GaussianRationalSyntheticDivision.qadd_congr (GaussianRationalFiniteSum.sum_zero _ _)
        ((body_at zero C p q (anchor J) j).eqTrans
          (NonprincipalTaylorWeightBounds.summand_factor C p q (anchor J) j one))).eqTrans
        (GaussianRationalSyntheticDivision.qzero_add _ (GaussianRationalHorner.qmul_canonical _ _)))
  exact bound_congr eh.eqSymm (Common.mul_one_right _) (Common.mul_one_right _)
    (bounded_product _ _ _ _ _ _ (le_refl _) (le_refl _) hrow
      (NonprincipalTaylorUnitWeight.weight_bounded_one p (anchor J) j one (anchor_positive J) (le_refl _)))

/-- A uniform absolute cap for every literal coefficient of any retained
nonprincipal packet. The proof uses the one-row prefix and its entire
inverse-square tail, at the unmodified phase and mesh clocks. -/
theorem coefficient_bound (q b J s j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    let T := entry (block q) b
    Γ ⊢[PRAAx] bounded (scheduledExponentCoefficient (sndT T) q (fstT T) J s j) (magnitude q J) one := by
  let T := entry (block q) b
  let N := cutoff q J s
  let t := valuePrecision q J s j
  let p := logStage N j s
  let C := valueTable (sndT T) q (fstT T) t
  let A : PTm n := pw (num 3) (num 8)
  have hq' := Common.one_le_of_pos hq
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos
  have hcut : Γ ⊢[PRAAx] coefficient C (one + pred N) p q (anchor J) j ≐
      scheduledExponentCoefficient (sndT T) q (fstT T) J s j := by
    have e : Γ ⊢[PRAAx] one + pred N ≐ N := by ipra_lc -natEq (Common.pos_of_one_le hN)
    change Γ ⊢[PRAAx] coefficient C (one + pred N) p q (anchor J) j ≐ coefficient C N p q (anchor J) j
    ipra_rw [e]
  have dist := NonprincipalTaylorCutoffTail.retained_cutoff_distance q b one (pred N) t p J j hq hb (le_refl one)
  have hsmall := norm_from_distance_same (le_refl one)
    (distance_congr hcut (.eqRefl _) (.eqRefl _) (.eqRefl _) dist) (coefficient_head_bound q b t p J j hq hb)
  have hA : Γ ⊢[PRAAx] anchor J ≐ num 1024 * ((J + num 12) * (J + num 12)) :=
    congrMul (pw_numeral 2 10) (Common.pw_two _)
  have h₄ : Γ ⊢[PRAAx] le (num 4) (succ (anchor J)) := by
    ipra_le! with [hA, (by ipra_pos : Γ ⊢[PRAAx] le one ((J + num 12) * (J + num 12)))]
  have low : Γ ⊢[PRAAx] le ((pw two (num 11) * one) * pw (num 4) two) (magnitude q J) :=
    le_mul_mono (mul_le_mul_left _ (by ipra_pos)) (pw_le_pw _ h₄)
  have numbers : Γ ⊢[PRAAx] le (A + A) ((pw two (num 11) * one) * pw (num 4) two) := by
    dsimp only [A]
    ipra_rw [pw_numeral 3 8, (pw_numeral 2 11 : Γ ⊢[PRAAx] pw two (num 11) ≐ _),
      (pw_numeral 4 2 : Γ ⊢[PRAAx] pw (num 4) two ≐ _)]
    exact le_of_eq_add (d := num 19646) (by ipra_ring)
  exact GaussianCoefficientNameBounds.bounded_radius_mono_one (le_trans numbers low) hsmall


private theorem leading_bound (q b J k : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] GaussianTaylorSplitCore.status (source (sndT T) q (fstT T) J k) (horizon q J k) ≐ one) :
    let T := entry (block q) b
    let S := source (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] rationalLE (qL1 (GaussianTaylorSplitCore.lead S (horizon q J k)))
      (fraction (two*magnitude q J) one) := by
  intro T S
  let B := horizon q J k
  let i := GaussianRationalPolynomialDegree.first S B
  let N := termCountFor q J k
  have hN := Common.pos_of_one_le (termCountFor_positive (Γ := Γ) q J k)
  have hi := GaussianRationalPolynomialDegree.found_of_flag_one S B hs
  have hiN : Γ ⊢[PRAAx] lt i N := lt_congr (.eqRefl _) hN.eqSymm hi
  have hic : Γ ⊢[PRAAx] lt i (length S) := lt_congr (.eqRefl _) (source_length _ _ _ _ _).eqSymm hi
  have hcanon := GaussianRationalSyntheticDivision.canonical_coefficient_at S i
    (NonprincipalExponentTaylorTable.scheduled_canonical (sndT T) q (fstT T) J k) hic
  have he := (GaussianRationalPolynomialDegree.trimmed_head S B hs).eqTrans
    ((GaussianTranslatedNonconstant.recode_eq _ hcanon).eqTrans
      (NonprincipalExponentTaylorTable.scheduled_lookup (sndT T) q (fstT T) J k i hiN))
  have h := bound_congr he.eqSymm (.eqRefl _) (.eqRefl _)
    (coefficient_bound q b J (coefficientPrecisionFor q J k) (monus N (succ i)) hq hb)
  exact GaussianRationalL1Algebra.qL1_of_bounded _ _ _ (le_refl one) h

/-- The unchanged split stage pays the cleared coefficient budget on
the integer disk of radius `anchor J + 1`. -/
theorem scheduled_budget (q b J k : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) b
    let S := source (sndT T) q (fstT T) J (succ k)
    let B := horizon q J (succ k)
    Γ ⊢[PRAAx] le (errorNumerator S B (succ (anchor J))*unit (succ k))
      (one*errorDenominator S B (splitStage q J k)) := by
  intro T S B
  let R := succ (anchor J)
  let t := splitStage q J k
  let d := GaussianTaylorSplitCore.degree S B
  let N := termCountFor q J (succ k)
  let c := qL1 (GaussianTaylorSplitCore.lead S B)
  let A := two*magnitude q J
  let G := diskCost q J k
  let u := strictBinaryLength G
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B t).eqSymm.eqTrans hs
  have hlead : Γ ⊢[PRAAx] rationalLE c (fraction A one) := leading_bound q b J (succ k) hq hb htag
  have hL := GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
    (natural_representation c (GaussianRationalL1.qL1_nonnegative (GaussianTaylorSplitCore.lead S B)))
    (fraction_represents A one (le_refl one)) hlead
  have hC : Γ ⊢[PRAAx] le (numerator c) (A * denominatorOf c) := by ipra_le! with [hL]
  have hD : Γ ⊢[PRAAx] le (succ d) N :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (termCountFor_positive q J (succ k))).eqSymm
      (Common.succ_le_succ (GaussianRationalPolynomialDegree.degree_le S B))
  have cap : Γ ⊢[PRAAx] le (A * pw R N) G :=
    mul_le_mul_right _ (by ipra_le! using [A] : Γ ⊢[PRAAx] le A (two * succ (magnitude q J)))
  have base : Γ ⊢[PRAAx] le (pw R (succ d) * numerator c) (G * denominatorOf c) := by
    ipra_le! with [le_mul_mono (pw_le_pw_exp (by ipra_pos : Γ ⊢[PRAAx] le one R) hD) hC,
      mul_le_mul_right (denominatorOf c) cap]
  have hbl : Γ ⊢[PRAAx] le (two + monus G one) (unit u) :=
    (GaussianRootSchedule.binary_length_correct (two + monus G one)).andE₁
  have hbin : Γ ⊢[PRAAx] le G (unit u) := by ipra_le! with [Common.le_add_monus G one, hbl]
  change Γ ⊢[PRAAx] le (pw R (succ d) * numerator c * unit (succ k))
    (one * (denominatorOf c * pw two (succ k + u)))
  ipra_rw [pw_add two (succ k) u]
  exact le_congr (.eqRefl _) (by ipra_lc [unit])
    (mul_le_mul_right (unit (succ k)) (le_trans base (mul_le_mul_right (denominatorOf c) hbin)))

/-- This is the original split stage and the original scheduled table,
with the same half of the dyadic error budget as the paper. -/
theorem scheduled_error (q b J k z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one) :
    let T := entry (block q) b
    let S := source (sndT T) q (fstT T) J (succ k)
    let B := horizon q J (succ k)
    Γ ⊢[PRAAx] distanceBounded (evaluate S z)
      (evaluate (GaussianTaylorSplitCore.returnedPolynomial S B (splitStage q J k)) z) one (unit (succ k)) := by
  intro T S B
  let R := succ (anchor J)
  let t := splitStage q J k
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B t).eqSymm.eqTrans hs
  exact distance_radius_mono _ _ _ _ _ _ (error_denominator_positive S B t) (unit_positive (succ k))
    (scheduled_budget q b J k hq hb hs)
    (buffer_error S B t z R (source_length _ _ _ _ _) htag (Common.one_le_succ _) hz)

/-- Every actual centered listed root is an approximate zero of the
unchanged source Taylor table at the same dyadic error. -/
theorem listed_root_residual (q b J k i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hi : let T := entry (block q) b
      Γ ⊢[PRAAx] lt i (length (roots (sndT T) q (fstT T) J k)))
    (hz : let T := entry (block q) b
      Γ ⊢[PRAAx] bounded (entry (roots (sndT T) q (fstT T) J k) i) (succ (anchor J)) one) :
    let T := entry (block q) b
    let z := entry (roots (sndT T) q (fstT T) J k) i
    Γ ⊢[PRAAx] bounded (evaluate (source (sndT T) q (fstT T) J (succ k)) z) one (unit (succ k)) := by
  let T := entry (block q) b
  let S := source (sndT T) q (fstT T) J (succ k)
  let B := horizon q J (succ k)
  let t := splitStage q J k
  let R := roots (sndT T) q (fstT T) J k
  let z := entry R i
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B t).eqSymm.eqTrans hs
  have hidx := lt_congr (.eqRefl _) (GaussianTaylorSplitCore.root_count S B t htag) hi
  have e := (GaussianTaylorSplitCore.returned_product_evaluation S B t z htag).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
      (GaussianReconstructionRoots.product_listed_zero R _ i hidx)).eqTrans
        (GaussianRationalSyntheticDivision.qmul_zero_right _))
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ (unit_positive (succ k))).iffMp
    (distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _) (scheduled_error q b J k z hq hb hs hz))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorSplitValueError
