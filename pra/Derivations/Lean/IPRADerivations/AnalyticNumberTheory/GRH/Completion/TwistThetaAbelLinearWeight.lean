import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Multiplying a positive descending row by its index costs a
positive scaled drop and one next-row value in its total variation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAbelLinearWeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_represents)
open GaussianPositiveRealArithmetic (positive numerator natural_representation)
open GaussianPositiveRadiusFiniteSum (boundBy add_bound multiply_bound)
open GaussianRationalHorner (canonical canonical_unique qzero qadd qmul represents_congr ofGaussian_canonical)
open GaussianRationalMetric (qsub qnegative qnegative_canonical qsub_canonical)
open GaussianRationalNaturalScale (natScale naturalPoint natScale_as_product natScale_add natScale_one_canonical natScale_sub
  natScale_canonical natural_point_represents natScale_congr)
open GaussianRationalReciprocal (bounded_negative)
open GaussianRationalSyntheticDivision (qsub_congr qzero_add)
open GaussianReciprocalHorner (qadd_zero_right)
open RationalGaussianEmbedding (canonical_axis_roundtrip embed_from_representation)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A nonnegative real Gaussian value is its own norm majorant. -/
theorem positive_self (q : PTm n) (can : Γ ⊢[PRAAx] canonical q) (sign : Γ ⊢[PRAAx] positive q) :
    Γ ⊢[PRAAx] boundBy q q := by
  let a := fstT q
  let A := numerator a
  let B := denominatorOf a
  have hB := RationalArgmin.denominator_positive (Γ := Γ) a
  have axis := canonical_axis_roundtrip q can sign.andE₁
  have scalar := embed_from_representation a _ B (natural_representation a sign.andE₂)
  have repr := represents_congr axis (GaussianRootAlgebra.equal_refl _) (.eqRefl _) scalar
  have read := canonical_unique q (radiusPoint A B) (radiusNumerator A) B can (ofGaussian_canonical _ _ hB)
    hB repr (radius_represents A B hB)
  exact .andI sign (GaussianRationalReciprocal.bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded A B hB))

private theorem negative_by_positive (q : PTm n) (can : Γ ⊢[PRAAx] canonical q) (sign : Γ ⊢[PRAAx] positive q) :
    Γ ⊢[PRAAx] boundBy (qnegative q) q := by
  have cap := positive_self q can sign
  exact .andI sign (bounded_negative q _ _ (RationalArgmin.denominator_positive (fstT q)) cap.andE₂)

private theorem natural_self (k : PTm n) : Γ ⊢[PRAAx] boundBy (naturalPoint k) (naturalPoint k) :=
  positive_self _ (ofGaussian_canonical _ _ (le_refl one)) (GaussianPositiveRealArithmetic.positive_natural k)

/-- A row of the Abel variation uses the exact difference between
consecutive linearly weighted coefficients, with a positive majorant. -/
theorem weighted_drop_bound (j a b : PTm n) (can : Γ ⊢[PRAAx] canonical b)
    (hb : Γ ⊢[PRAAx] positive b) (drop : Γ ⊢[PRAAx] positive (qsub a b)) :
    Γ ⊢[PRAAx] boundBy (qsub (natScale j a) (natScale (succ j) b)) (qadd (natScale j (qsub a b)) b) := by
  let w := natScale j a
  let v := natScale j b
  let d := natScale j (qsub a b)
  have step : Γ ⊢[PRAAx] natScale (succ j) b ≐ qadd v b :=
    (natScale_congr (succ_eq_add_one j) (.eqRefl b)).eqTrans
      ((natScale_add j one b).eqTrans (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl v)
        (natScale_one_canonical b can)))
  have read := (qsub_congr (qadd_zero_right w (natScale_canonical j a)).eqSymm step).eqTrans
    (QSumTactics.qsum_qsub_qadd_shuffle w qzero v b)
  have equal : Γ ⊢[PRAAx] qsub (natScale j a) (natScale (succ j) b) ≐ qadd d (qnegative b) :=
    read.eqTrans (GaussianRationalSyntheticDivision.qadd_congr (natScale_sub j a b)
      (qzero_add (qnegative b) (qnegative_canonical b)))
  have cap := multiply_bound _ _ _ _ (natural_self j) (positive_self (qsub a b) (qsub_canonical a b) drop)
  have dCap : Γ ⊢[PRAAx] boundBy d d := GaussianPositiveRadiusFiniteSum.bound_congr
    (natScale_as_product j (qsub a b)).eqSymm (natScale_as_product j (qsub a b)).eqSymm cap
  exact GaussianPositiveRadiusFiniteSum.bound_congr equal.eqSymm (.eqRefl _) (add_bound _ _ _ _ dCap (negative_by_positive b can hb))

#print axioms weighted_drop_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAbelLinearWeight
