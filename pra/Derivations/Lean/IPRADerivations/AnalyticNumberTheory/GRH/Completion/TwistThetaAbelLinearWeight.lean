import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Multiplying a positive descending row by its index costs a
positive scaled drop and one next-row value in its total variation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAbelLinearWeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_represents)
open GaussianPositiveRealArithmetic (positive numerator natural_representation)
open GaussianPositiveRadiusFiniteSum (boundBy add_bound multiply_bound)
open GaussianRationalHorner (canonical canonical_unique qadd represents_congr ofGaussian_canonical)
open GaussianRationalMetric (qsub qnegative qsub_canonical)
open GaussianRationalNaturalScale
  (natScale naturalPoint natScale_as_product natScale_add natScale_one_canonical natScale_sub)
open GaussianRationalReciprocal (bounded_negative)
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
  have equal : Γ ⊢[PRAAx] qsub (natScale j a) (natScale (succ j) b) ≐ qadd (natScale j (qsub a b)) (qnegative b) := by
    have step : Γ ⊢[PRAAx] natScale (succ j) b ≐ qadd (natScale j b) b := by
      ipra_rw [succ_eq_add_one j, natScale_add j one b, natScale_one_canonical b can]
    ipra_gauss_eq with [step, natScale_sub j a b, can]
  have dCap : Γ ⊢[PRAAx] boundBy (natScale j (qsub a b)) (natScale j (qsub a b)) := by
    ipra_rw [natScale_as_product j (qsub a b)]
    exact multiply_bound _ _ _ _ (natural_self j) (positive_self (qsub a b) (qsub_canonical a b) drop)
  exact GaussianPositiveRadiusFiniteSum.bound_congr equal.eqSymm (.eqRefl _)
    (add_bound _ _ _ _ dCap (negative_by_positive b can hb))

#print axioms weighted_drop_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAbelLinearWeight
