import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakWave
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakDecay

/-! On each 2B mesh the nearest Jacobi term has a uniform
lower bound. Each mode beyond its immediate neighbors has a
geometric upper bound in the same denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootUnitReserve (root_sample_unit_reserve)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalLowerBounds (lower product_lower)
open GaussianRationalMetric (bounded)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiNormalizer (tailClock)
open TerminalVacuumJacobiOrigin (odd time timeDenominator)
open TerminalVacuumJacobiOriginFloor (phaseClock decay_floor)
open TerminalVacuumJacobiOriginSchedule (lowerDenominator lateIndex ceiling tail_time head_time)
open TerminalVacuumJacobiSigmaPeakWave (offset central)
open TerminalVacuumJacobiSigmaPhaseFloor (phase_floor)
open TerminalVacuumJacobiSummand (sample wave phaseIndex phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem den (N d : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hd : Γ ⊢[PRAAx] le one d) : Γ ⊢[PRAAx] le one (d*((two*N)*(two*N))) := by
  have hm := Common.one_le_mul _ _ Common.one_le_two hN
  exact Common.one_le_mul _ _ hd (Common.one_le_mul _ _ hm hm)

theorem peak (p q N c d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (phaseClock n) p)
    (hq : Γ ⊢[PRAAx] le (num 8*lowerDenominator c d) (unit q)) :
    Γ ⊢[PRAAx] lower (sample p q N c d a b (mode true N b zero))
      (num 21) (num 32*lowerDenominator c d) := by
  let A := offset true N b zero
  have h := central N b hN
  have timeBound : Γ ⊢[PRAAx] le (c*(A*A)) (ceiling c d*(d*((two*N)*(two*N)))) :=
    le_trans (mul_le_mul_left c (Common.mul_le_mul h h))
      (le_congr (by unfold time odd; ipra_ring) (by unfold timeDenominator; ipra_ring)
        (mul_le_mul_right (N*N) (head_time c d hd)))
  have raw := decay_floor q _ _ _ (den N d hN hd) timeBound hq
  have hO := order_positive N hN
  have r := phase_floor p _ _ hO (le_of_lt (remainder_range (phaseIndex N a b (mode true N b zero)) _ hO)) hp
  have hD : Γ ⊢[PRAAx] le one (num 8*lowerDenominator c d) :=
    Common.one_le_mul _ _ (by ipra_le!) (GaussianFactorBudget.power_positive _ _ (by ipra_le!))
  exact GaussianRationalLowerBounds.lower_congr (.eqRefl _) (by ipra_ring)
    (by unfold lowerDenominator; ipra_ring) (product_lower _ _ _ _ _ _ hD (by ipra_le!) raw r)

theorem far (p q N c d k : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (scale : Γ ⊢[PRAAx] le (two*d) c)
    (hp : Γ ⊢[PRAAx] le (num 552) p)
    (hq : Γ ⊢[PRAAx] le (tailClock c d k) (unit q))
    (large : Γ ⊢[PRAAx] le (N*odd (succ k)) (zabs (wave N b i))) :
    Γ ⊢[PRAAx] bounded (sample p q N c d a b i)
      one (num 4*lowerDenominator c d*pw (num 8) k) := by
  have timeBound := le_trans (le_congr (by unfold timeDenominator; ipra_ring :
      Γ ⊢[PRAAx] lateIndex c d k*timeDenominator d*(N*N) ≐ lateIndex c d k*(d*((two*N)*(two*N))))
    (by unfold time; ipra_ring : Γ ⊢[PRAAx] time c (succ k)*(N*N) ≐ c*((N*odd (succ k))*(N*odd (succ k))))
    (mul_le_mul_right (N*N) (tail_time c d k hd scale))) (mul_le_mul_left c (Common.mul_le_mul large large))
  have hO := order_positive N hN
  exact TerminalVacuumJacobiSigmaPeakDecay.decay _ _ _ _ _ _ _ (den N d hN hd) timeBound hq
    (root_sample_unit_reserve p _ _ hO (le_of_lt (remainder_range (phaseIndex N a b i) _ hO)) hp)

#print axioms peak
#print axioms far

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakSample
