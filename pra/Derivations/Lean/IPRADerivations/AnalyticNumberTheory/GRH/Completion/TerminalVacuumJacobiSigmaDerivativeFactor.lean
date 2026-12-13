import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaAngularRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelSchedule
import IPRADerivations.Core.AlgebraTactics

/-! Read the relative derivative model at the original half-period.
The time comparison has an error at the original Gaussian clock.
The angular and π clocks are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerDecayMesh (observation)
open GaussianFourierPhasePoint (point point_bound point_negate)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne minusOne)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TerminalVacuumJacobiDerivativeRows (derivativeSample)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiOrigin (odd time timeDenominator)
open TerminalVacuumJacobiSigmaAngularRows (angle rawAngle angular_bound)
open TerminalVacuumJacobiSigmaDerivativeRows (sample_at slope_scaled)
open TerminalVacuumJacobiSigmaRadialFactor (leading factor_at)
open TerminalVacuumJacobiSigmaRelativeTail (weighted)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one

def piValue (h : PTm n) := fraction (piNumerator h) (piDenominator h)

def commonFactor (q c e H h : PTm n) :=
  qmul (leading q c e (c*(H*H))) (piValue h)

def relative (back : Bool) (p q c e k : PTm n) :=
  qmul (angle back p (succ k)) (weighted q c e k)

def rowError (K : PTm n) := num 112*odd K

theorem pi_bound (h : PTm n) : Γ ⊢[PRAAx] bounded (piValue h) (num 4) one := by
  let A := piNumerator h
  let B := piDenominator h
  have hB := (pi_guard (Γ := Γ) h).andE₁
  have read := fraction_is_radius_point A B hB
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hB (le_refl one)
      (le_congr (Common.mul_one_right A).eqSymm (.eqRefl _) (pi_sample_upper h)) (radius_bounded A B hB))

theorem signed_rotation (back : Bool) (p j : PTm n) :
    Γ ⊢[PRAAx] qmul (rawAngle back p j) (point back (odd j) one) ≐
      qmul (angle back p j) (point false (odd j) one) := by
  cases back
  · exact .eqRefl _
  · let a := rawAngle true p j
    let v := point false (odd j) one
    let m : PTm n := minusOne
    have right : Γ ⊢[PRAAx] point true (odd j) one ≐ qmul m v :=
      (point_negate _ _ (le_refl one)).eqSymm.eqTrans (negative_as_minusOne _)
    have left : Γ ⊢[PRAAx] qmul m a ≐ angle true p j := (negative_as_minusOne a).eqSymm
    exact (qmul_congr (.eqRefl _) right).eqTrans ((qmul_associative a m v).eqSymm.eqTrans
      (qmul_congr ((qmul_commutative a m).eqTrans left) (.eqRefl _)))

/-- Isolate a common actual radial sample and the π observation before
estimating the finite derivative tail. Each pair of original phase and
signed frequency is retained. -/
theorem tail_at (back : Bool) (p q c e H h k : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le (two*e) c) (hp : Γ ⊢[PRAAx] le (num 552) p) :
    Γ ⊢[PRAAx] distanceBounded
      (derivativeSample p q two c e H h Z1 Z0 (mode back two Z0 (succ k)))
      (qmul (commonFactor q c e H h) (relative back p q c e k)) (rowError (succ k)) (unit q) := by
  let j := succ k
  let S := c*(H*H)
  let G := observation (S+time c j) (timeDenominator e) q
  let L := leading q c e S
  let R := TerminalVacuumJacobiSigmaRelativeSample.observation q c e k
  let a := rawAngle back p j
  let b := angle back p j
  let I := point false (odd j) one
  let P := piValue h
  let C := qmul (qmul b I) P
  have first := qmul_congr (Γ := Γ) (.eqRefl (qmul G a)) (slope_scaled back h j)
  have align : Γ ⊢[PRAAx] qmul (qmul G a) (qmul (point back (odd j) one) P) ≐ qmul C G :=
    (qmul_associative G a _).eqTrans
      ((qmul_congr (.eqRefl _) ((qmul_associative a _ P).eqSymm.eqTrans
        (qmul_congr (signed_rotation back p j) (.eqRefl _)))).eqTrans (qmul_commutative G C))
  have read := (sample_at back p q c e H h j he).eqTrans (first.eqTrans align)
  have endEq : Γ ⊢[PRAAx] qmul C (qmul L R) ≐ qmul (qmul L P) (qmul b (qmul I R)) :=
    (qmul_commutative C (qmul L R)).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_commutative (qmul b I) P)).eqTrans
        ((qmul_shuffle L R P (qmul b I)).eqTrans
          (qmul_congr (.eqRefl _) ((qmul_commutative R (qmul b I)).eqTrans (qmul_associative b I R)))))
  have hb : Γ ⊢[PRAAx] bounded b two one := by
    exact bounded_radius_mono _ _ _ _ _ (by ipra_le!) (le_refl one)
      (by ipra_le!) (angular_bound back p j hp)
  have hI := point_bound (Γ := Γ) false (odd j) one (odd j) one (le_refl one) (le_refl one)
    (le_congr (mul_comm _ _) (.eqRefl _) (le_refl _))
  have hC := bounded_product_one (bounded_product_one hb hI) (pi_bound h)
  have close := distance_mul_left_one (unit_positive q) hC (factor_at q c e S k he hc)
  exact distance_congr read.eqSymm endEq (by unfold rowError; ipra_ring) (.eqRefl _) close

#print axioms pi_bound
#print axioms signed_rotation
#print axioms tail_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeFactor
