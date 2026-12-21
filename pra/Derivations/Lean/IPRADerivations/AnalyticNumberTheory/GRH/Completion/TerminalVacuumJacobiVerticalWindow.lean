import IPRADerivations.Foundations.NumeralPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalRows
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeometricSumBounds

/-! The two signed vertical errors sum uniformly over the original
window, on a fixed quotient interval. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open ComplexLogarithmRemainder (code subst_code)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianGeometricSumBounds (cappedDecay sum_capped_on)
open GaussianRationalHorner (qmul ofGaussian subst_ofGaussian)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiCoefficient (root numerator denominator)
open TerminalVacuumJacobiComplexSlope (betaNumerator betaSample)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow)
open TerminalVacuumJacobiHorizontalRate (maxFrequency uniformMoment sampleCap initialMoment)
open TerminalVacuumJacobiSnapshotWindow (subst_root subst_numerator subst_denominator)
open TerminalVacuumJacobiVerticalIncrement (extent observationBudget)
open TerminalVacuumJacobiVerticalPhase (phaseCap budgetAt)
open TerminalVacuumJacobiVerticalRate (errorCap clockCost row_rate)
open TerminalVacuumJacobiVerticalRows (quotientWindow residualBody residualData subst_residualData residual_fold residual_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairError (d B : PTm n) := two*errorCap d B

ipra_subst [betaNumerator, betaSample, maxFrequency, extent] [ZT.subst_ofNat]
ipra_subst [sampleCap, TerminalVacuumJacobiFrequencyDecay.momentCap] [pw]
ipra_subst [initialMoment, uniformMoment, errorCap, pairError]
ipra_subst observationBudget [phaseCap,budgetAt,TerminalVacuumSignedPhaseAdd.subst_budget,
  TerminalVacuumJacobiSignedPhaseLinear.budget,TerminalVacuumJacobiPhaseLinear.budget,
  CharacterRootConjugateComplement.conjugateBudget,CharacterRootComplement.complementProductBudget,
  CharacterRootPhaseCutoffs.productBudget,GaussianRadiusExponentialLipschitzRate.subst_factor,
  TwistThetaPiFrozenArgument.subst_scaleRadius,pw]
ipra_subst clockCost

/-- Uniform bound for the original finite vertical quotient against
beta times the signed horizontal derivative window. -/
theorem window_rate (p q N d h H B K t u : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hu : Γ ⊢[PRAAx] le one u)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat u)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (qTail : Γ ⊢[PRAAx] le (num 6*K) q)
    (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B K*u) N)
    (centre : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient (b+ZT.ofNat u) N)) :
    let c := numerator d h
    let e := denominator h
    Γ ⊢[PRAAx] distanceBounded (quotientWindow p q N c e H K u a b)
      (qmul (betaSample d h) (derivativeWindow p q N c e H h K a b))
      (num 8*(pairError d B*u)) (num 7*N) := by
  intro c e
  let Z := betaSample d h
  let y := residualData p q N c e H h Z u a b
  let A := pairError d B*u
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      cappedDecay residualBody (var 0) (Syn.shift y) (Syn.shift A) (Syn.shift N)) := by
    ipra_enter [hj] with [hN,hd,hu,early,late,band,hp,hh,clock,qTail,paid,small,centre] using
      [A,y,Z,c,e,subst_pairError,subst_residualData,subst_zabs,subst_phasePrecisionFloor,
        subst_unit,subst_clockCost,subst_maxFrequency,subst_extent,subst_betaSample,subst_root,subst_numerator,
        subst_denominator,ZT.subst_eq,ZT.subst_add,ZT.subst_ofNat,subst_quotient]
    ipra_scope j sh Δ
    let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
    let a' := w a
    let b' := w b
    let c' := numerator (sh d) (sh h)
    let e' := denominator (sh h)
    let Z' := betaSample (sh d) (sh h)
    have oneMode (back : Bool) := row_rate back (sh p) (sh q) (sh N) (sh d) (sh h) (sh H) (sh t)
      (sh u) (sh B) (sh K) j a' b' hN hd hu early late band hj hp hh clock qTail paid small centre
    have hT := Common.one_le_mul _ _ hN (unit_positive (Γ := Δ) (num 3*j))
    have row := qsum_distance_add_same hT (oneMode false) (oneMode true)
    have eq := residual_at (Γ := Δ) (sh p) (sh q) (sh N) c' e' (sh H) (sh h) Z' (sh u) j a' b'
    exact bound_congr eq.eqSymm (by unfold pairError sh Syn.shift; ipra_ring)
      (congrMul (.eqRefl _) (pw_pow_numeral 2 3 j).eqSymm) row
  have bound := sum_capped_on residualBody K y A N hN rows
  exact bound_congr (residual_fold p q N c e H h Z u K a b).eqSymm (.eqRefl _) (.eqRefl _) bound

#print axioms window_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalWindow
