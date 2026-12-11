import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinMajorant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierLowPower
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexEndpointBudget
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness

/-! The original low-time strip cells use the detector's exact lower norm
sample and the same rounding allowance as the left edge. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierLowCell

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (powerF powerData)
open GaussianEuclideanDistanceName (fraction fraction_represents fraction_order)
open GaussianExponentialRealPart (squarePrecision)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents nonnegative_of_representation)
open GaussianRationalMetric (qnormSq qnormSq_represents bounded)
open GaussianRationalSumMajorant (majorized)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply multiply_monotone)
open TwistThetaMarkedEnvelope (lower)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cell_squared_bound (u v a b A D p : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hθ : Γ ⊢[PRAAx] bounded v A D)
    (hu : Γ ⊢[PRAAx] RationalValueBounds.upper (qnormSq u) (fraction b a) one (unit p)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (qmul u v))
      (add (weightedNorm v b a) (fraction (A*A) ((D*D)*unit p))) := by
  let P := unit p
  let W := qnormSq v
  let e := fraction one P
  have hP : Γ ⊢[PRAAx] le one P := unit_positive p
  have hDD := positive_product D D hD hD
  have hW : Γ ⊢[PRAAx] le one (rawDen v*rawDen v) :=
    positive_product _ _ (raw_den_positive v) (raw_den_positive v)
  have sign := nonnegative_of_representation W _ _ hW
    (qnormSq_represents v (rawGaussian v) (rawDen v) (raw_den_positive v) (raw_represents v))
  have order := RationalConvexEndpointBudget.order_of_upper _ _ one P hP hu
  have prod := multiply_monotone W (qnormSq u) (add (fraction b a) e) sign order
  have left := (RationalAlgebra.multiply_commutative (Γ := Γ) W (qnormSq u)).eqTrans
    (GaussianRationalProductWitness.norm_multiply u v).eqSymm
  have right := (RationalAlgebra.multiply_add (Γ := Γ) W (fraction b a) e).eqTrans
    (RationalAlgebra.add_congr (RationalAlgebra.multiply_commutative W (fraction b a)) (.eqRefl _))
  have total := rationalLE_congr left right prod
  have eNonnegative := nonnegative_of_representation e one P hP (fraction_represents one P hP)
  have error := RationalAlgebra.multiply_monotone_right W (fraction (A*A) (D*D)) e eNonnegative hθ
  have err := (RationalNonnegativePowers.fraction_multiply (A*A) (D*D) one P hDD hP).eqTrans
    (by ipra_congr (fraction (var 0) (var 1) : PTm 2) with [Common.mul_one_right (A*A), .eqRefl _])
  exact transitive total (GaussianRationalSyntheticBounds.add_monotone _ _ _ _
    (reflexive (weightedNorm v b a)) (rationalLE_congr (.eqRefl _) err error))

/-- A native low-time cell with `Re(s) ≥ 1/2` is bounded by its literal
refined detector observation with the usual root rounding margin. -/
theorem low_cell_majorized (v p z R B a b A D H : PTm n)
    (h : Γ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source z R B two a b)
    (hD : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] bounded v A D)
    (hH : Γ ⊢[PRAAx] le one H)
    (paid : Γ ⊢[PRAAx] le ((A*A)*(H*H)) ((D*D)*unit p)) :
    let x := powerData z B a b
    let u := ap2 powerF (squarePrecision powerF p x) x
    Γ ⊢[PRAAx] majorized (qmul u v) (add (lower v b a H) (fraction two H)) := by
  intro x u
  have actual := cell_squared_bound u v a b A D p hD cap
    (TwistThetaStripMollifierLowPower.original_squared_upper p z R B a b h)
  have hd := positive_product _ _ (positive_product D D hD hD) (unit_positive p)
  have hHH := positive_product H H hH hH
  have expense := fraction_order _ _ _ _ hd hHH (le_congr (mul_comm _ _) (one_mul _).eqSymm paid)
  have budget := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ (reflexive (weightedNorm v b a)) expense
  exact TwistThetaLeftMellinMajorant.majorized_of_squared_bound (qmul u v) v a b H h.andE₂.andE₁.andE₁ hH
    (transitive actual budget)

#print axioms low_cell_majorized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierLowCell
