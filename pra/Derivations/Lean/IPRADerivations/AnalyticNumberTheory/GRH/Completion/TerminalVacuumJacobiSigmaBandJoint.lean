import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandNeighbor

/-! Combine the two possible orientations of the neighboring pair at the same observation clock and recover the weighted central floor. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandJoint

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem room (q c d L : PTm n)
    (hq : Γ ⊢[PRAAx] le (gaussianClock c d L) (unit q)) :
    Γ ⊢[PRAAx] le (num 512) (unit q) := by
  have ht : Γ ⊢[PRAAx] le (num 4) (lateIndex c d L) := by unfold lateIndex ceiling; ipra_le!
  have h := GaussianExponentialReference.unit_monotone ht
  exact le_trans (le_congr (by ipra_ring) (congrMul (.eqRefl (num 32)) (pw_numeral 2 4).eqSymm)
    (le_refl (num 32*num 16))) (le_trans (mul_le_mul_left (num 32) h) (le_trans (le_add_right _ _) hq))

theorem pair (p q N c d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (num 552) p) (hq : Γ ⊢[PRAAx] le (num 512) (unit q))
    (hc : Γ ⊢[PRAAx] le (two*d) c) (hm : Γ ⊢[PRAAx] band N b) :
    Γ ⊢[PRAAx] bounded (adjacent p q N c d a b) (num 540) (num 1000) := by
  have h := (bounds N b hN hm).andE₂
  have h100 : Γ ⊢[PRAAx] le one (num 100) := by ipra_le!
  have h1000 : Γ ⊢[PRAAx] le one (num 1000) := by ipra_le!
  refine .orE h.andE₂.andE₂ ?_ ?_
  · have left := far p q N c d a b (mode false N b zero) hN.wk hd.wk hp.wk hq.wk hc.wk
      (Γ := le (two*N) (offset false N b zero) :: Γ) Prf.hyp0
    have right := near p q N c d a b (mode true N b one) hN hd hp hq hc h.andE₂.andE₁
    exact bounded_radius_mono _ _ _ _ _ h100.wk h1000.wk (by ipra_le!)
      (MetricTactics.bounded_sum_same h100.wk left right.wk)
  · have left := near p q N c d a b (mode false N b zero) hN hd hp hq hc h.andE₁
    have right := far p q N c d a b (mode true N b one) hN.wk hd.wk hp.wk hq.wk hc.wk
      (Γ := le (two*N) (offset true N b one) :: Γ) Prf.hyp0
    exact bounded_radius_mono _ _ _ _ _ h100.wk h1000.wk (by ipra_le!)
      (MetricTactics.bounded_sum_same h100.wk left.wk right)

theorem peak (p q N c d C : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (phaseClock n) p)
    (h : Γ ⊢[PRAAx] lower (observation (argument c (offset true N b zero)) (divisor N d) q) C (num 100)) :
    Γ ⊢[PRAAx] lower (center p q N c d a b) (C*num 9) (num 1000) := by
  have hO := order_positive N hN
  have ph := phase_bound p _ _ (num 9) (num 10) hO
    (le_of_lt (remainder_range (phaseIndex N a b (mode true N b zero)) _ hO))
    (by ipra_le!) (by ipra_le!) hp
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (product_lower _ _ _ _ _ _ (by ipra_le!) (by ipra_le!) h ph)

#print axioms room
#print axioms pair
#print axioms peak

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandJoint
