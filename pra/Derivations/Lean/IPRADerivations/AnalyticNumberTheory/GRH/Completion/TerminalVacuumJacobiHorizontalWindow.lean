import IPRADerivations.Foundations.NumeralPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHorizontalRate
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeometricSumBounds

/-! The geometric row error sums to one uniform horizontal
difference-quotient bound on the actual finite holomorphic window.
Its constant is independent of the cutoff and the period denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHorizontalWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianGeometricSumBounds (cappedDecay sum_capped_on)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiDerivativeRows
  (quotientWindow derivativeWindow residualBody residualData subst_residualData residual_at residual_fold)
open TerminalVacuumJacobiHorizontalRate
  (clockCost maxFrequency observationBudget sampleCap initialMoment uniformMoment errorCap row_rate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairError (B : PTm n) := two*errorCap B

ipra_subst [maxFrequency, sampleCap, TerminalVacuumJacobiFrequencyDecay.momentCap] [pw]
ipra_subst [initialMoment, uniformMoment, errorCap, pairError]
ipra_subst observationBudget [TerminalVacuumJacobiHorizontalIncrement.additionBudget,TerminalVacuumSignedPhaseAdd.subst_budget,
  TerminalVacuumJacobiSignedPhaseLinear.budget,TerminalVacuumJacobiPhaseLinear.budget,
  CharacterRootConjugateComplement.conjugateBudget,CharacterRootComplement.complementProductBudget,
  CharacterRootPhaseCutoffs.productBudget,GaussianRadiusExponentialLipschitzRate.subst_factor,
  TwistThetaPiFrozenArgument.subst_scaleRadius,pw]
ipra_subst clockCost

/-- A uniform first-order remainder bound for the whole original
horizontal quotient, with the corresponding signed derivative sum.
The only cutoff dependence is in the observation and local-step
guards, rather than in the error radius. -/
theorem window_rate (p q N c e H B K t h u : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (hu : Γ ⊢[PRAAx] le one u) (hB : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (late : Γ ⊢[PRAAx] le (num 6*K) q) (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (num 4*maxFrequency B K*u) N) :
    Γ ⊢[PRAAx] distanceBounded (quotientWindow p q N c e H K u a b) (derivativeWindow p q N c e H h K a b)
      (num 8*(pairError B*u)) (num 7*N) := by
  let y := residualData p q N c e H h u a b
  let A := pairError B*u
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      cappedDecay residualBody (var 0) (Syn.shift y) (Syn.shift A) (Syn.shift N)) := by
    ipra_enter [hj] with [hN,he,hc,hu,hB,hp,hh,late,paid,small] using
      [A,y,subst_pairError,subst_residualData,subst_zabs,subst_phasePrecisionFloor,
        subst_unit,subst_clockCost,subst_maxFrequency]
    ipra_scope j sh Δ
    let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
    let a' := w a
    let b' := w b
    have oneMode (back : Bool) := row_rate back (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (sh B)
      (sh K) (sh t) (sh h) (sh u) j a' b' hN he hc hu hB hj hp hh late paid small
    have hT := Common.one_le_mul _ _ hN (unit_positive (Γ := Δ) (num 3*j))
    have row := qsum_distance_add_same hT (oneMode false) (oneMode true)
    have sum := residual_at (Γ := Δ) (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (sh h) (sh u) j a' b'
    exact bound_congr sum.eqSymm (by unfold pairError sh Syn.shift; ipra_ring)
      (congrMul (.eqRefl _) (pw_pow_numeral 2 3 j).eqSymm) row
  have bound := sum_capped_on residualBody K y A N hN rows
  exact bound_congr (residual_fold p q N c e H h u K a b).eqSymm (.eqRefl _) (.eqRefl _) bound

#print axioms window_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHorizontalWindow
