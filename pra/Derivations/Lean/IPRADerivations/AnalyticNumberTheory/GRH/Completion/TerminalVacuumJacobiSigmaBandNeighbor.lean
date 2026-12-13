import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandPhase

/-! In the vertical middle third, the two neighboring samples are jointly bounded by 54/100. One uses the quadratic at 4/3 and the other the quadratic at 2. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandNeighbor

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem estimate (p q N c d u v A B R : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (num 552) p)
    (hv : Γ ⊢[PRAAx] le one v) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] le (u*divisor N d) (v*argument c (zabs (wave N b i))))
    (cap : Γ ⊢[PRAAx] le (A*denominator v) (B*numerator u v))
    (budget : Γ ⊢[PRAAx] le ((B*unit q+two*A)*num 65*num 100) (R*(A*unit q*num 64))) :
    Γ ⊢[PRAAx] bounded (sample p q N c d a b i) R (num 100) := by
  have raw := decay _ _ _ _ _ _ q (den N d hN hd) hv hA hB h cap
  have hO := order_positive N hN
  have ph := root_sample_unit_reserve p _ _ hO (le_of_lt (remainder_range (phaseIndex N a b i) _ hO)) hp
  have v := Common.one_le_mul _ _ hA (unit_positive q)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_le!
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ v h64) (by ipra_le!) budget
    (bounded_product _ _ _ _ _ _ v h64 raw ph)

theorem near (p q N c d : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (num 552) p) (hq : Γ ⊢[PRAAx] le (num 512) (unit q))
    (hc : Γ ⊢[PRAAx] le (two*d) c)
    (h : Γ ⊢[PRAAx] le (num 5*N) (num 3*zabs (wave N b i))) :
    Γ ⊢[PRAAx] bounded (sample p q N c d a b i) (num 33) (num 100) := by
  refine estimate p q N c d (num 4) (num 3) (num 29) (num 9) _ _ _ _ hN hd hp
    (by ipra_le!) (by ipra_le!) (by ipra_le!) ?_ (by unfold numerator denominator; ipra_le!) ?_
  · have r := Common.mul_le_mul hc (Common.mul_le_mul h h)
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 3) by ipra_le!)
    unfold argument divisor
    ipra_le sl r+2*𝔞 d*(𝔞 N)^2
  · ipra_le 2748*sl hq+1029976

theorem far (p q N c d : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (num 552) p) (hq : Γ ⊢[PRAAx] le (num 512) (unit q))
    (hc : Γ ⊢[PRAAx] le (two*d) c)
    (h : Γ ⊢[PRAAx] le (two*N) (zabs (wave N b i))) :
    Γ ⊢[PRAAx] bounded (sample p q N c d a b i) (num 21) (num 100) := by
  refine estimate p q N c d two one (num 5) one _ _ _ _ hN hd hp
    (le_refl _) (by ipra_le!) (le_refl _) ?_ (by unfold numerator denominator; ipra_le!) ?_
  · unfold argument divisor
    ipra_le sl (Common.mul_le_mul hc (Common.mul_le_mul h h))
  · ipra_le 220*sl hq+47640

#print axioms near
#print axioms far

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandNeighbor
