import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakSample

/-! Each remaining Jacobi row contains one extra step of
geometric decay on the positive side. The same numerator 9 pays
both signs after extracting the two initial rows. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakPair

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open MetricTactics (bounded_sum_same)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiNormalizer (tailClock)
open TerminalVacuumJacobiOriginSchedule (lowerDenominator)
open TerminalVacuumJacobiSigmaPeakSample (far)
open TerminalVacuumJacobiWindow (body body_at data)
open private late_mono from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row (p q N c d k : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (scale : Γ ⊢[PRAAx] le (two*d) c) (hp : Γ ⊢[PRAAx] le (num 552) p)
    (hq : Γ ⊢[PRAAx] le (tailClock c d (succ k)) (unit q)) :
    Γ ⊢[PRAAx] bounded (inst2 body (succ (succ k)) (data p q N c d a b))
      (num 9) (num 32*lowerDenominator c d*pw (num 8) k) := by
  let D := num 32*lowerDenominator c d*pw (num 8) k
  let X := num 4*lowerDenominator c d*pw (num 8) k
  have hX : Γ ⊢[PRAAx] le one X :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!) (GaussianFactorBudget.power_positive _ _ (by ipra_le!)))
      (GaussianFactorBudget.power_positive _ _ (by ipra_le!))
  have hD : Γ ⊢[PRAAx] le one D := le_congr (.eqRefl _) (by unfold D X; ipra_ring)
    (Common.one_le_mul (num 8) X (by ipra_le!) hX)
  have pos := far p q N c d (succ k) a b _ hN hd scale hp hq
    (TerminalVacuumJacobiSigmaPeakWave.positive N (succ (succ k)) b hN)
  have neg := far p q N c d k a b _ hN hd scale hp (le_trans (late_mono c d k _ (le_succ_self _)) hq)
    (TerminalVacuumJacobiSigmaPeakWave.negative N (succ k) b hN)
  have de : Γ ⊢[PRAAx] num 4*lowerDenominator c d*pw (num 8) (succ k) ≐ D :=
    (congrMul (.eqRefl _) (pw_succ _ _)).eqTrans (by unfold D; ipra_ring)
  have f := bound_congr (.eqRefl _) (.eqRefl _) de pos
  have g := GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ (num 8) D hX hD (by unfold X D; ipra_le!) neg
  exact bound_congr (body_at _ _ _ _ _ _ _ _).eqSymm (by ipra_ring) (.eqRefl _) (bounded_sum_same hD f g)

#print axioms row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakPair
