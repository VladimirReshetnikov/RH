import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightPower

/-! The uncontracted centered affine-exponential row also approximates
the actual contracted right-origin cell on the common time mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinPolynomialRow

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianAffineExponentialFold (rowValue)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (source coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaLeftMellinPolynomial (late_weighted_power_distance)
open TwistThetaMellinAffinePower (centered affineRow)
open TwistThetaMellinFrozenPower (cutoff logSample)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaRightOriginGrid (cell)
open TwistThetaRightPhase (gridPhase gridData grid_phase_at rawPhase phase)
open TwistThetaRightPower (right_weight_comparison)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A paid observation of the time-weighted phase gives the same stored
Taylor row throughout the range where its phase estimate applies. -/
theorem origin_row_distance_of_weight (f : PTm 2) (i N d V j p x z q w B M L r C T : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (observedWeight : Γ ⊢[PRAAx] distanceBounded (rawPhase q (shifted w B) B (succ i) V)
      (qmul (radiusPoint (succ i) V) (phase q w B (succ i) V)) (two*V+num 10*succ i) (V*unit q))
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (logs : Γ ⊢[PRAAx] le (GaussianNameBounds.U GaussianPositiveRationalLogarithm.logF
      (GaussianPositiveRationalLogarithm.data (succ i) V)) L)
    (late : Γ ⊢[PRAAx] le r q) (room : Γ ⊢[PRAAx] le (succ i) (T*V))
    (cap : Γ ⊢[PRAAx] bounded (thetaSum f N d (succ i) V j p x z) C one) :
    let a := succ i
    let weight := qmul (radiusPoint one V) (thetaSum f N d a V j p x z)
    Γ ⊢[PRAAx] distanceBounded (cell f gridPhase i N d V j p x z (gridData q w B V))
      (rowValue (cutoff M L r) (affineRow weight (logSample M L r a V)) (centered (shifted w B) B))
      ((num 7+num 10*T)*C) (V*unit r) := by
  intro a weight
  let θ := thetaSum f N d a V j p x z
  let step := radiusPoint one V
  let time := radiusPoint a V
  let h := phase q w B a V
  let observed := rawPhase q (shifted w B) B a V
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ i
  have shiftedSource : Γ ⊢[PRAAx] source (shifted w B) B a V := .andI hB (.andI ha hV)
  have hU := unit_positive (Γ := Γ) r
  have hQ := unit_positive (Γ := Γ) q
  have hVU := positive_product V (unit r) hV hU
  have bigger := GaussianExponentialReference.unit_monotone late
  have atTime : Γ ⊢[PRAAx] le (two*V+num 10*a) ((two+num 10*T)*V) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_left (two*V) (mul_le_mul_left (num 10) room))
  have paid : Γ ⊢[PRAAx] le ((two*V+num 10*a)*unit r) ((two+num 10*T)*(V*unit q)) :=
    le_trans (mul_le_mul_right (unit r) atTime)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left ((two+num 10*T)*V) bigger))
  have proximity := distance_radius_mono _ _ _ _ _ _ (positive_product V (unit q) hV hQ) hU paid
    observedWeight
  have weightBound : Γ ⊢[PRAAx] bounded weight C V :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one_right hV (radius_bounded one V hV) cap)
  have first := distance_mul_left hV hU weightBound
    (distance_symmetric observed (qmul time h) _ _ hU proximity)
  have sourceRead : Γ ⊢[PRAAx] cell f gridPhase i N d V j p x z (gridData q w B V) ≐
      qmul weight (qmul time h) :=
    (qmul_congr (.eqRefl step) (qmul_congr (.eqRefl (qmul θ time)) (grid_phase_at q w B V i))).eqTrans
      ((qmul_congr (.eqRefl step) (qmul_associative θ time h)).eqTrans
        (qmul_associative step θ (qmul time h)).eqSymm)
  have second := late_weighted_power_distance (shifted w B) B a V M L r q C V weight shiftedSource late disk logs hV weightBound
  exact distance_congr sourceRead.eqSymm (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hVU first second)

/-- At the right vertex, replacing the actual contracted phase and
time factor by the shared uncontracted Taylor row costs at most
C(7+10T)/(V·2^r) at times up to T. -/
theorem right_origin_row_distance (f : PTm 2) (i N d V j p x z q w B M L r C T : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (rightLine : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (logs : Γ ⊢[PRAAx] le (GaussianNameBounds.U GaussianPositiveRationalLogarithm.logF
      (GaussianPositiveRationalLogarithm.data (succ i) V)) L)
    (late : Γ ⊢[PRAAx] le r q) (room : Γ ⊢[PRAAx] le (succ i) (T*V))
    (cap : Γ ⊢[PRAAx] bounded (thetaSum f N d (succ i) V j p x z) C one) :
    let a := succ i
    let weight := qmul (radiusPoint one V) (thetaSum f N d a V j p x z)
    Γ ⊢[PRAAx] distanceBounded (cell f gridPhase i N d V j p x z (gridData q w B V))
      (rowValue (cutoff M L r) (affineRow weight (logSample M L r a V)) (centered (shifted w B) B))
      ((num 7+num 10*T)*C) (V*unit r) := by
  have hs : Γ ⊢[PRAAx] source w B (succ i) V := .andI hB (.andI (Common.one_le_succ i) hV)
  exact origin_row_distance_of_weight f i N d V j p x z q w B M L r C T hB hV
    (right_weight_comparison q w B (succ i) V hs rightLine) disk logs late room cap

#print axioms origin_row_distance_of_weight
#print axioms right_origin_row_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinPolynomialRow
