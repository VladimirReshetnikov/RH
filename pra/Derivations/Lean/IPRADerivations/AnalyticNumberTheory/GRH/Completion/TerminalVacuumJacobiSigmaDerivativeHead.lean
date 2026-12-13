import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDerivativeTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPhaseFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHalfPeriodPhase

/-! The two leading derivative terms add in the same direction:
the half-turn reversal of the backward phase cancels its negative
frequency. The exact leading factor is shared with the suffix. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeHead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open CharacterRootObservation (rootSample)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierPhasePoint (point point_add point_bound)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootSchedule (binaryLength binary_length_correct)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiDerivativeRows (derivativeSample derivativeBody derivative_body_at)
open TerminalVacuumJacobiGaugeCoordinates (holomorphicIndex phaseCorrection phase_split)
open TerminalVacuumJacobiHalfPeriodPhase (clock opposite_turn phase_opposite)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiOrigin (odd)
open TerminalVacuumJacobiOriginFloor (phaseClock)
open TerminalVacuumJacobiSigmaAngularRows (angle rawAngle)
open TerminalVacuumJacobiSigmaDerivativeFactor (commonFactor piValue signed_rotation)
open TerminalVacuumJacobiSigmaDerivativeRows (sample_at slope_scaled)
open TerminalVacuumJacobiSigmaDerivativeTail (actualData)
open TerminalVacuumJacobiSigmaPhaseFloor (phase_floor imaginary_floor)
open TerminalVacuumJacobiSummand (phaseOrder order_positive phaseIndex)
open TerminalVacuumSignedPhaseAdd (budget)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one
local notation "O" => phaseOrder (two : PTm n)

def summand (back : Bool) (p : PTm n) := qmul (angle back p zero) (point false (odd zero) one)
def normalizedHead (p : PTm n) := qadd (summand false p) (summand true p)
def idealHead (p : PTm n) := qmul (angle false p zero) (point false (odd zero+odd zero) one)

def separationClock (n : ℕ) : PTm n := clock (binaryLength (num 8*(budget+pw (num 3) (num 8))))

private theorem read_raw_phase (back : Bool) (p j : PTm n) :
    Γ ⊢[PRAAx] rawAngle back p j ≐ rootSample p O
      (remainder (phaseIndex two Z1 Z0 (mode back two Z0 j)) O) := by
  let i := mode back two Z0 j
  have split := ZT.toZ_eq (phase_split (Γ := Γ) two Z1 Z0 i)
  have eq : Γ ⊢[PRAAx] ZT.eq (holomorphicIndex two Z1 Z0 i-phaseIndex two Z1 Z0 i) (ZT.ofNat O*Z0) := by
    ipra_lc [phaseCorrection] -split
  exact phase_congr p O _ _ _ (order_positive two Common.one_le_two) eq

private theorem read_sample (back : Bool) (p q c e H h : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] derivativeSample p q two c e H h Z1 Z0 (mode back two Z0 zero) ≐
      qmul (commonFactor q c e H h) (summand back p) := by
  let G := TerminalVacuumJacobiSigmaRadialFactor.leading q c e (c*(H*H))
  let a := rawAngle back p zero
  let I : PTm n := point back (odd zero) one
  let P := piValue h
  let C := commonFactor q c e H h
  have s := sample_at (Γ := Γ) back p q c e H h zero he
  have pure := qmul_congr (.eqRefl (qmul G a)) (slope_scaled (Γ := Γ) back h zero)
  have regroup : Γ ⊢[PRAAx] qmul (qmul G a) (qmul I P) ≐ qmul C (qmul a I) :=
    (qmul_associative G a _).eqTrans ((qmul_congr (.eqRefl _)
      ((qmul_associative a I P).eqSymm.eqTrans (qmul_commutative (qmul a I) P))).eqTrans
      (qmul_associative G P (qmul a I)).eqSymm)
  exact s.eqTrans (pure.eqTrans (regroup.eqTrans (qmul_congr (.eqRefl _) (signed_rotation back p zero))))

/-- The first row of the original finite derivative has the exact
same leading factor as the factored derivative suffix. -/
theorem read_head (p q c e H h : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] inst2 derivativeBody zero (actualData p q c e H h) ≐
      qmul (commonFactor q c e H h) (normalizedHead p) := by
  exact (derivative_body_at p q two c e H h zero Z1 Z0).eqTrans
    ((qadd_congr (read_sample false p q c e H h he) (read_sample true p q c e H h he)).eqTrans
      (qmul_add (commonFactor q c e H h) (summand false p) (summand true p)).eqSymm)

/-- After moving the sign of the backward branch into its sampled
phase, the observed leading pair is within 1/8 of the doubled
positive-phase term. -/
theorem comparison (p : PTm n) (hp : Γ ⊢[PRAAx] le (separationClock n) p) :
    Γ ⊢[PRAAx] distanceBounded (normalizedHead p) (idealHead p) one (num 8) := by
  let E : PTm n := budget+pw (num 3) (num 8)
  let t := binaryLength (num 8*E)
  let i := point false (odd (zero : PTm n)) one
  let a := phaseIndex two Z1 Z0 (mode false two Z0 (zero : PTm n))
  let b := phaseIndex two Z1 Z0 (mode true two Z0 (zero : PTm n))
  have phase := phase_opposite p t a b Z0 hp (opposite_turn (Γ := Γ) zero)
  have hU := unit_positive (Γ := Γ) t
  have phaseRead : Γ ⊢[PRAAx] distanceBounded (angle true p zero) (angle false p zero) E (unit t) :=
    distance_symmetric _ _ _ _ hU (distance_congr (read_raw_phase false p zero).eqSymm
      ((MetricTactics.qnegative_congr (read_raw_phase true p zero)).eqSymm) (.eqRefl _) (.eqRefl _) phase)
  have hI : Γ ⊢[PRAAx] LeanProofs.IPRA.Analysis.GaussianRationalMetric.bounded i one one :=
    point_bound false _ _ _ _ (le_refl one) (le_refl one) (by unfold odd; ipra_le!)
  have moved := distance_mul_left_one hU hI phaseRead
  have err : Γ ⊢[PRAAx] distanceBounded (summand true p) (summand false p) E (unit t) :=
    distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (one_mul E) (.eqRefl _) moved
  have doubled := (qmul_add (Γ := Γ) (angle false p zero) i i).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) (point_add false _ _ _ (le_refl one)))
  have near := distance_congr (.eqRefl _) doubled (zero_add E) (.eqRefl _)
    (qsum_distance_add_same hU (distance_refl_zero (summand false p) _ hU) err)
  have pay := (binary_length_correct (Γ := Γ) (num 8*E)).andE₁
  exact distance_radius_mono _ _ _ _ _ _ hU (by ipra_le!)
    (le_congr (mul_comm _ _) (one_mul _).eqSymm pay) near

/-- The ideal leading pair has radius at least 3/2. -/
theorem ideal_floor (p : PTm n) (hp : Γ ⊢[PRAAx] le (phaseClock n) p) :
    Γ ⊢[PRAAx] lower (idealHead p) (num 3) two := by
  let a := phaseIndex two Z1 Z0 (mode false two Z0 (zero : PTm n))
  have hO := order_positive (Γ := Γ) (two : PTm n) Common.one_le_two
  have h4 : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_le!
  have pure := phase_floor p O (remainder a O) hO (le_of_lt (remainder_range _ _ hO)) hp
  have h := lower_congr (read_raw_phase false p zero).eqSymm (.eqRefl _) (.eqRefl _) pure
  have double := imaginary_floor (Γ := Γ) (odd zero+odd zero)
  have prod := product_lower _ _ _ _ _ _ h4 (le_refl one) h double
  exact GaussianRationalLowerOrder.lower_mono _ _ _ _ _ (by ipra_le!) Common.one_le_two
    (by unfold odd; ipra_le!) prod

#print axioms read_head
#print axioms comparison
#print axioms ideal_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeHead
