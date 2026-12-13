import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandJoint

/-! Exclude the fixed three-mode cancellation for each of the two small normalizer ceilings. The center clears the neighboring pair and the exact cancellation allowance jointly. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandSmall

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
open TerminalVacuumJacobiSigmaBandClock (index scale reserve paid)
open TerminalVacuumJacobiSigmaBandLarge (center_floor neighbor)
open GaussianRationalLowerOrder (lower_upper_order lower_mono)
open TerminalVacuumJacobiSigmaBandTaylor (numerator denominator)
open TerminalVacuumJacobiSigmaBandDecay (decay)
open TerminalVacuumJacobiSigmaBandPhase (phase_bound)
open TerminalVacuumJacobiSigmaBandConflict (gap)
open TerminalVacuumJacobiSigmaBandOffsets (bounds)
open TerminalVacuumJacobiSigmaBandNeighbor (near far)
open TerminalVacuumJacobiSigmaBandJoint (room peak)
open private lower_den_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem small (p q N c d L : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le (two*d) c)
    (hp : Γ ⊢[PRAAx] le (phaseFloor n) p)
    (hq : Γ ⊢[PRAAx] le (gaussianClock c d L) (unit q))
    (hk : Γ ⊢[PRAAx] (floor c d ≐ zero) ⋎ (floor c d ≐ one))
    (hm : Γ ⊢[PRAAx] band N b)
    (hs : Γ ⊢[PRAAx] bounded (main p q N c d a b) (num 75) (num 128*lowerDenominator c d)) :
    Γ ⊢[PRAAx] le one zero := by
  have h := (separation N c d b hN hd hm).andE₁
  have t := room q c d L hq
  have ph : Γ ⊢[PRAAx] le (num 552) p := le_trans (le_add_left _ _) hp
  have pc : Γ ⊢[PRAAx] le (phaseClock n) p := le_trans (le_add_right _ _) hp
  have y := TerminalVacuumJacobiSigmaBandJoint.pair p q N c d a b hN hd ph t hc hm
  have hD := den N d hN hd
  have h1000 : Γ ⊢[PRAAx] le one (num 1000) := by ipra_le!
  refine .orE hk ?_ ?_
  · have e : (floor c d ≐ zero) :: Γ ⊢[PRAAx] ceiling c d ≐ one := congrSucc Prf.hyp0
    have r := TerminalVacuumJacobiSigmaBandRate.first _ _ _ hD.wk t.wk
      (le_congr (.eqRefl _) (congrMul e (.eqRefl _)) h.wk)
    have x := peak p q N c d _ a b hN.wk pc.wk r
    have he := (congrAp2 powF e (.eqRefl (num 3))).eqTrans (pw_numeral 3 1)
    have m := bound_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl _) he) hs.wk
    have bad := gap _ _ _ _ _ (num 200) h1000.wk x y.wk
      (bounded_radius_mono _ (num 75) (num 128*num 3) _ _ (by ipra_le 383) h1000.wk (by ipra_le 1800) m)
    ipra_le sl bad+33
  · have e : (floor c d ≐ one) :: Γ ⊢[PRAAx] ceiling c d ≐ two := congrSucc Prf.hyp0
    have r := TerminalVacuumJacobiSigmaBandRate.second _ _ _ hD.wk t.wk
      (le_congr (.eqRefl _) (congrMul e (.eqRefl _)) h.wk)
    have x := peak p q N c d _ a b hN.wk pc.wk r
    have he := (congrAp2 powF e (.eqRefl (num 3))).eqTrans (pw_numeral 3 2)
    have m := bound_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl _) he) hs.wk
    have bad := gap _ _ _ _ _ (num 70) h1000.wk x y.wk
      (bounded_radius_mono _ (num 75) (num 128*num 9) _ _ (by ipra_le 1151) h1000.wk (by ipra_le 5640) m)
    ipra_le sl bad+28

#print axioms small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandSmall
