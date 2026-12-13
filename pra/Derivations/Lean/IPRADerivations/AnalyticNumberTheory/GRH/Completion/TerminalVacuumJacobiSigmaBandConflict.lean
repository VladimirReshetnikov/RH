import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandLarge

/-! A three-mode cancellation is impossible for every normalizer ceiling T ≥ 3 in the vertical middle third. -/

set_option autoImplicit false
set_option maxHeartbeats 295000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandConflict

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gap (x y D A C E : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] lower x A D)
    (hy : Γ ⊢[PRAAx] bounded y C D)
    (hm : Γ ⊢[PRAAx] bounded (qadd x y) E D) :
    Γ ⊢[PRAAx] le A (E+C) := by
  have upper := MetricTactics.bounded_difference_same hD hm hy
  have eq : Γ ⊢[PRAAx] qmul (radiusPoint one one) x ≐ qsub (qadd x y) y := by
    ipra_gauss_eq using [radiusPoint,GaussianDominantPairAlgebra.radiusNumerator]
  have floor := product_lower (radiusPoint one one) x one one _ _ (le_refl _) hD
    (TerminalVacuumJacobiSigmaPhaseFloor.radius_floor one one (le_refl _)) hx
  have h := lower_upper_order _ _ _ _ _ hD hD (lower_congr eq (one_mul _) (one_mul _) floor) upper
  exact Common.mul_cancel_le hD (le_congr (mul_comm _ _) (mul_comm _ _) h)

theorem large (p q N c d L k : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (phaseFloor n) p)
    (hq : Γ ⊢[PRAAx] le (gaussianClock c d L) (unit q))
    (hk : Γ ⊢[PRAAx] floor c d ≐ succ (succ k))
    (hm : Γ ⊢[PRAAx] band N b)
    (hs : Γ ⊢[PRAAx] bounded (main p q N c d a b) (num 75) (num 128*lowerDenominator c d)) :
    Γ ⊢[PRAAx] le one zero := by
  have h := separation N c d b hN hd hm
  have z := paid q c d L k hk hq
  have ph : Γ ⊢[PRAAx] le (num 552) p := le_trans (le_add_left _ _) hp
  have hS : Γ ⊢[PRAAx] le one (scale k) := GaussianFactorBudget.power_positive _ _ (by ipra_le!)
  have h6 := Common.one_le_mul (num 6) _ (by ipra_le!) hS
  have h96 := Common.one_le_mul (num 96) _ (by ipra_le!) hS
  have h32 := Common.one_le_mul (num 32) _ (by ipra_le!) hS
  have x := center_floor p q N c d k a b hN hd (le_trans (le_add_right _ _) hp) z.andE₂ hk h.andE₁
  have y := MetricTactics.bounded_sum_same h6
    (neighbor p q N c d k a b (mode false N b zero) hN hd ph z.andE₁ hk h.andE₂.andE₁)
    (neighbor p q N c d k a b (mode true N b one) hN hd ph z.andE₁ hk h.andE₂.andE₂)
  have e := TerminalVacuumJacobiSigmaBandClock.denominator c d k hk
  have m := bound_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl _) e) hs
  have hmD := Common.one_le_mul (num 128) _ (by ipra_le!)
    (Common.one_le_mul (num 9) _ (by ipra_le!) hS)
  have bad := gap _ _ _ (num 63) (num 32) (num 7) h96
    (lower_mono _ _ _ _ _ h32 h96 (by ipra_le!) x)
    (bounded_radius_mono _ _ _ _ _ h6 h96 (by ipra_le!) y)
    (bounded_radius_mono _ _ _ _ _ hmD h96 (by ipra_le!) m)
  ipra_le sl bad+23

#print axioms gap
#print axioms large

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandConflict
