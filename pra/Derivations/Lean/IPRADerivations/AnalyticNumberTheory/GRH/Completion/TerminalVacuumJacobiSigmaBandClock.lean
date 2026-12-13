import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandTimes

/-! A common dyadic exponent for both adjacent modes when the normalizer ceiling is at least three. Its unit pays eight times the new central denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandClock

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def index (k : PTm n) := two*k+num 5
def scale (k : PTm n) := pw (num 3) (succ k)

theorem reserve (k : PTm n) :
    Γ ⊢[PRAAx] le (num 8*scale k) (unit (index k)) := by
  have h : Γ ⊢[PRAAx] le (pw (num 3) k) (pw (num 4) k) := pw_le_pw k (by ipra_le!)
  have step : Γ ⊢[PRAAx] unit (index k) ≐ pw (num 4) k*num 32 :=
    (pw_add two _ _).eqTrans (congrMul ((pw_pow two two k).eqSymm.eqTrans
      (congrAp2 powF (.eqRefl k) (pw_numeral 2 2))) (pw_numeral 2 5))
  refine le_congr (congrMul (.eqRefl _) (pw_succ (num 3) k).eqSymm) step.eqSymm ?_
  ipra_le 24*sl h+8*𝔞(pw (num 4) k)

theorem denominator (c d k : PTm n) (hk : Γ ⊢[PRAAx] floor c d ≐ succ (succ k)) :
    Γ ⊢[PRAAx] lowerDenominator c d ≐ num 9*scale k :=
  (congrAp2 powF (congrSucc hk) (.eqRefl (num 3))).eqTrans
    ((pw_succ _ _).eqTrans ((congrMul (pw_succ _ _) (.eqRefl _)).eqTrans (by unfold scale; ipra_ring)))

theorem paid (q c d L k : PTm n) (hk : Γ ⊢[PRAAx] floor c d ≐ succ (succ k))
    (hq : Γ ⊢[PRAAx] le (gaussianClock c d L) (unit q)) :
    Γ ⊢[PRAAx] le (num 32*unit (index k)) (unit q) ⋏ le (num 8*scale k) (unit q) := by
  have h : Γ ⊢[PRAAx] le (index k) (lateIndex c d L) := by
    have e : Γ ⊢[PRAAx] ceiling c d ≐ succ (succ (succ k)) := congrSucc hk
    refine le_congr (.eqRefl _) (congrAdd (congrMul (.eqRefl _) e.eqSymm) (.eqRefl _)) ?_
    unfold index
    ipra_le!
  have s : Γ ⊢[PRAAx] le (scale k) (lowerDenominator c d) :=
    le_congr (.eqRefl _) (denominator c d k hk).eqSymm (by ipra_le!)
  exact .andI (le_trans (mul_le_mul_left _ (GaussianExponentialReference.unit_monotone h))
      (le_trans (le_add_right _ _) hq))
    (le_trans (mul_le_mul_left _ s) (le_trans (le_add_left _ _) hq))

#print axioms reserve
#print axioms denominator
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandClock
