import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandDecay
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayAddition
import IPRADerivations.Analysis.Names.Rates.Order.GaussianRationalLowerPerturbation

/-! At times up to 1/9 and 2/9, bound the actual Gaussian observations below using their linear Taylor error and their exact observation clock. -/

set_option autoImplicit false
set_option maxHeartbeats 265000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalReciprocal (bounded_product bound_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder euclidean remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_neg)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiSummand (wave halfIndex sample phaseIndex phaseOrder order_positive)
open TerminalVacuumJacobiSigmaPeakWave (offset)
open TerminalVacuumJacobiSigmaPeakWindow (center adjacent main truncate)
open TerminalVacuumJacobiOriginFloor (phaseClock)
open TerminalVacuumJacobiOriginSchedule (lowerDenominator)
open private den from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakSample
open TerminalVacuumJacobiNormalizer (tailClock gaussianClock phaseFloor)
open TerminalVacuumJacobiOriginSchedule (ceiling lateIndex)
open GaussianEulerDecayMesh (observation)
open TerminalVacuumJacobiDyadicDecay (decay_at)
open CharacterRootUnitReserve (root_sample_unit_reserve)
open TerminalVacuumJacobiSigmaBandOrbit (band)
open TerminalVacuumJacobiSigmaBandTimes (divisor argument floor separation)
open TerminalVacuumJacobiOriginFloor (decay_floor)
open TerminalVacuumJacobiSigmaPhaseFloor (phase_floor)
open GaussianRationalMetric (qsub)
open GaussianDominantPairAlgebra (radiusPoint)

open GaussianEulerDecayAddition (original_decay_linear_remainder decay_point_bounded)
open GaussianEulerIntegrandName (decayPoint)
open GaussianRationalSyntheticDivision (qone qadd_sub_cancel)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalLowerPerturbation (lower_near_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

theorem close (a b p t R S : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hp : Γ ⊢[PRAAx] le (num 512) (unit p))
    (ha : Γ ⊢[PRAAx] le (num 9*a) (t*b))
    (ht : Γ ⊢[PRAAx] le t (num 9))
    (hR : Γ ⊢[PRAAx] le (num 100*t) (num 9*R))
    (hS : Γ ⊢[PRAAx] le (num 100*(t*t)+num 32) (num 81*S)) :
    Γ ⊢[PRAAx] distanceBounded (observation a b p) qone (S+R) (num 100) := by
  let x := decayPoint a b
  let V := unit p
  have hD : Γ ⊢[PRAAx] le one (num 100) := by ipra_le!
  have h9 : Γ ⊢[PRAAx] le one (num 9) := by ipra_le!
  have ab := Common.mul_cancel_le h9 (le_trans ha (mul_le_mul_right b ht))
  have y := original_decay_linear_remainder a b p hb ab
  have eq := qadd_sub_cancel (Γ := Γ) qone x (GaussianRationalMetric.qnegative_canonical _)
  have lin : Γ ⊢[PRAAx] distanceBounded (qadd qone x) qone a b :=
    bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (decay_point_bounded a b hb)
  have hB := Common.one_le_mul _ _ (Common.one_le_mul _ _ hb hb) (unit_positive (Γ := Γ) p)
  refine distance_triangle_same _ _ _ _ _ _ hD (distance_radius_mono _ _ _ _ _ _ hB hD ?_ y)
    (distance_radius_mono _ _ _ _ _ _ hb hD ?_ lin)
  · have sq := Common.mul_le_mul ha ha
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 81) by ipra_le!)
    ipra_le 100*𝔞 V*sl sq+(𝔞 b)^2*𝔞 V*sl hS+32*(𝔞 b)^2*sl hp+184*(𝔞 b)^2
  · apply Common.mul_cancel_le h9
    ipra_le 100*sl ha+𝔞 b*sl hR

theorem first (a b p : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hp : Γ ⊢[PRAAx] le (num 512) (unit p))
    (ha : Γ ⊢[PRAAx] le (num 9*a) (one*b)) :
    Γ ⊢[PRAAx] lower (observation a b p) (num 86) (num 100) := by
  have h := close a b p one (num 12) two hb hp ha (by ipra_le!) (by ipra_le!) (by ipra_le!)
  exact lower_congr (.eqRefl _) (Common.monus_of_eq (by ipra_ring)) (.eqRefl _)
    (lower_near_unit _ _ _ (by ipra_le!) (by ipra_le!) h)

theorem second (a b p : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hp : Γ ⊢[PRAAx] le (num 512) (unit p))
    (ha : Γ ⊢[PRAAx] le (num 9*a) (two*b)) :
    Γ ⊢[PRAAx] lower (observation a b p) (num 71) (num 100) := by
  have h := close a b p two (num 23) (num 6) hb hp ha (by ipra_le!) (by ipra_le!) (by ipra_le!)
  exact lower_congr (.eqRefl _) (Common.monus_of_eq (by ipra_ring)) (.eqRefl _)
    (lower_near_unit _ _ _ (by ipra_le!) (by ipra_le!) h)

#print axioms close
#print axioms first
#print axioms second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandRate
