import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfNeighbor

/-! A vertical half-period cannot have a small Jacobi window. The center contributes 288/384, the adjacent terms contribute at most 204/384 and the tail plus the small-window allowance costs at most 75/384. -/

set_option autoImplicit false
set_option maxHeartbeats 375000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfSeparation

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
open TerminalVacuumJacobiSigmaHalfWave (midway offsets peak)
open TerminalVacuumJacobiNormalizer (tailClock gaussianClock phaseFloor)
open TerminalVacuumJacobiOriginSchedule (ceiling lateIndex)
open GaussianEulerDecayMesh (observation)
open TerminalVacuumJacobiDyadicDecay (decay_at)
open CharacterRootUnitReserve (root_sample_unit_reserve)
open GaussianRationalMetric (qsub)
open GaussianDominantPairAlgebra (radiusPoint)
open TerminalVacuumJacobiWindow (window)
open TerminalVacuumJacobiSigmaPeakSeparation (threshold)
open TerminalVacuumJacobiSigmaHalfNeighbor (late adjacent_bound)
open private late_mono lower_den_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer
open private small_main from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakGap

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem conflict (A x y w : PTm n) (hA : Γ ⊢[PRAAx] le (num 3) A)
    (hx : Γ ⊢[PRAAx] lower x (num 3) (num 4))
    (hy : Γ ⊢[PRAAx] bounded y (num 34) (num 64))
    (h : Γ ⊢[PRAAx] distanceBounded w (qadd x y) (num 4) (num 7*A))
    (hw : Γ ⊢[PRAAx] bounded w one (num 128*A)) :
    Γ ⊢[PRAAx] le one zero := by
  have h1 : Γ ⊢[PRAAx] le one A := le_trans (by ipra_le!) hA
  have hD : Γ ⊢[PRAAx] le one (num 384) := by ipra_le!
  have small := bounded_radius_mono _ _ _ (num 75) _ (Common.one_le_mul _ _ (by ipra_le!) h1)
    hD (by ipra_le 9600*sl hA) (small_main A w _ h1 hw h)
  have cost := bounded_radius_mono _ _ _ (num 204) _ (by ipra_le!) hD (by ipra_le!) hy
  have upper := MetricTactics.bounded_difference_same hD small cost
  have eq : Γ ⊢[PRAAx] qmul (radiusPoint one one) x ≐ qsub (qadd x y) y := by
    ipra_gauss_eq using [radiusPoint,GaussianDominantPairAlgebra.radiusNumerator]
  have floor := product_lower (radiusPoint one one) x one one _ _ (le_refl _) (by ipra_le!)
    (TerminalVacuumJacobiSigmaPhaseFloor.radius_floor one one (le_refl _)) hx
  have bad := GaussianRationalLowerOrder.lower_upper_order _ _ _ _ _ (by ipra_le!) hD
    (lower_congr eq (.eqRefl _) (.eqRefl _) floor) upper
  ipra_le sl bad + 35

theorem separation (p q N c d L : PTm n) (a b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hd : Γ ⊢[PRAAx] le one d) (scale : Γ ⊢[PRAAx] le (two*d) c)
    (hp : Γ ⊢[PRAAx] le (phaseFloor n) p)
    (hq : Γ ⊢[PRAAx] le (gaussianClock c d (succ L)) (unit q))
    (hm : Γ ⊢[PRAAx] midway N b)
    (hw : Γ ⊢[PRAAx] bounded (window p q N c d (succ (succ L)) a b) one (threshold c d)) :
    Γ ⊢[PRAAx] le one zero := by
  have tail := le_trans (late_mono c d L _ (le_succ_self _)) (le_trans (le_add_right _ _) hq)
  have paid : Γ ⊢[PRAAx] le (num 552) p := le_trans (le_add_left _ _) hp
  have hA : Γ ⊢[PRAAx] le (num 3) (lowerDenominator c d) :=
    le_congr (pw_numeral 3 1) (.eqRefl _) (GaussianFactorBudget.power_monotone_length _ _ _
      (by ipra_le!) (Common.one_le_succ _))
  exact conflict _ _ _ _ hA
    (peak p q N c d a b hN hd (le_trans (le_add_right _ _) hp) hm)
    (adjacent_bound p q N c d a b hN hd scale paid (late q c d L tail) hm)
    (truncate p q N c d L a b hN hd scale paid tail) hw

#print axioms separation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfSeparation
