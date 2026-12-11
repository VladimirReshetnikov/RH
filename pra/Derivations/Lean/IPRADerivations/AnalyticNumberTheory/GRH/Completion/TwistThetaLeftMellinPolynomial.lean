import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinFineCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMellinAffinePower

/-! Rebase the actual left-cell norm clock into the fixed polynomial's
independent Taylor clock while retaining the precise original row weight. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianAffineExponentialFold (rowValue)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (source coefficient powerF powerData power_regular)
open GaussianExponentialRealPart (squarePrecision)
open GaussianFastValueCut (exponent)
open GaussianNameEquivalence (point_at)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_two_errors)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaLeftMellinFineCells (powerPrecision fineCell)
open TwistThetaMellinAffinePower (affineRow centered weighted_power_distance)
open TwistThetaMellinFrozenPower (precision cutoff logSample)
open TwistThetaOriginalTruncation (thetaSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem late_weighted_power_distance (z D a b M L p k C W w : PTm n)
    (hs : Γ ⊢[PRAAx] source z D a b) (late : Γ ⊢[PRAAx] le p k)
    (hM : Γ ⊢[PRAAx] bounded (coefficient z D) M one)
    (hL : Γ ⊢[PRAAx] le (GaussianNameBounds.U GaussianPositiveRationalLogarithm.logF
      (GaussianPositiveRationalLogarithm.data a b)) L)
    (hW : Γ ⊢[PRAAx] le one W) (hw : Γ ⊢[PRAAx] bounded w C W) :
    Γ ⊢[PRAAx] distanceBounded (qmul w (ap2 powerF k (powerData z D a b)))
      (rowValue (cutoff M L p) (affineRow w (logSample M L p a b)) (centered z D))
      (num 5*C) (W*unit p) := by
  let x := powerData z D a b
  let s := precision M p
  have hP := unit_positive (Γ := Γ) p
  have after : Γ ⊢[PRAAx] le p s := le_add_right _ _
  have observations := point_at powerF x k s (power_regular z D a b hs)
  have near := distance_two_errors _ _ _ _ _ (unit_positive k) (unit_positive s) hP
    (GaussianExponentialReference.unit_monotone late) (GaussianExponentialReference.unit_monotone after) observations
  have first := distance_mul_left hW hP hw near
  have second := weighted_power_distance z D a b M L p C W w hs hM hL hW hw
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (positive_product _ _ hW hP) first second)

/-- The Gaussian left cell, including its original mesh weight, is the
value of a fixed affine-exponential Taylor row up to 5C/(b*2^r). -/
theorem fine_cell_polynomial_distance (f : PTm 2) (i N prime U V R j p x z H T w B M L r C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one (U*R+i)) (hb : Γ ⊢[PRAAx] le one (V*R))
    (hM : Γ ⊢[PRAAx] bounded (coefficient w B) M one)
    (hL : Γ ⊢[PRAAx] le (GaussianNameBounds.U GaussianPositiveRationalLogarithm.logF
      (GaussianPositiveRationalLogarithm.data (U*R+i) (V*R))) L)
    (late : Γ ⊢[PRAAx] le r (powerPrecision T H))
    (cap : Γ ⊢[PRAAx] bounded (thetaSum f N (succ prime) (U*R+i) (V*R) j p x z) C one) :
    let a := U*R+i
    let b := V*R
    let wgt := qmul (radiusPoint one b) (thetaSum f N (succ prime) a b j p x z)
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one b) (fineCell f i N prime U V R j p x z H T w B))
      (rowValue (cutoff M L r) (affineRow wgt (logSample M L r a b)) (centered w B))
      (num 5*C) (b*unit r) := by
  intro a b wgt
  let y := powerData w B a b
  let k := squarePrecision powerF (powerPrecision T H) y
  let step := radiusPoint one b
  let θ := thetaSum f N (succ prime) a b j p x z
  let power := ap2 powerF k y
  have source : Γ ⊢[PRAAx] source w B a b := .andI hB (.andI ha hb)
  have wBound : Γ ⊢[PRAAx] bounded wgt C b := bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product_one_right hb (radius_bounded one b hb) cap)
  have adjusted : Γ ⊢[PRAAx] le r k := le_trans late (le_add_right _ _)
  have read : Γ ⊢[PRAAx] qmul wgt power ≐ qmul step (qmul power θ) :=
    (qmul_associative step θ power).eqTrans (qmul_congr (.eqRefl step) (qmul_commutative θ power))
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (late_weighted_power_distance w B a b M L r k C b wgt source adjusted hM hL hb wBound)

#print axioms late_weighted_power_distance
#print axioms fine_cell_polynomial_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinPolynomial
