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
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_represents radius_numerator_norm subst_radiusPoint)
open GaussianGeometricSumBounds (decay sum_bound_on)
open GaussianRationalFiniteSum (sum sum_canonical multiplyBody)
open GaussianRationalLowerBounds (lower lower_from_representation cancel_bounded_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product)
open QSumTactics (qsum_compile_mul_left qsum_read_mul_left qsum_distance_add_same)
open TerminalVacuumJacobiDerivativeRows
  (quotientWindow derivativeWindow residualBody residualData subst_residualData residual_at residual_fold)
open TerminalVacuumJacobiHorizontalRate
  (clockCost maxFrequency observationBudget sampleCap initialMoment uniformMoment errorCap row_rate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairError (B : PTm n) := two*errorCap B

ipra_subst maxFrequency
ipra_subst sampleCap [pw]
ipra_subst TerminalVacuumJacobiFrequencyDecay.momentCap [pw]
ipra_subst initialMoment
ipra_subst uniformMoment
ipra_subst errorCap
ipra_subst pairError
ipra_subst observationBudget [TerminalVacuumJacobiHorizontalIncrement.additionBudget,TerminalVacuumSignedPhaseAdd.subst_budget,
  TerminalVacuumJacobiSignedPhaseLinear.budget,TerminalVacuumJacobiPhaseLinear.budget,
  CharacterRootConjugateComplement.conjugateBudget,CharacterRootComplement.complementProductBudget,
  CharacterRootPhaseCutoffs.productBudget,GaussianRadiusExponentialLipschitzRate.subst_factor,
  TwistThetaPiFrozenArgument.subst_scaleRadius,pw]
ipra_subst clockCost

private theorem eighth_power (j : PTm n) : Γ ⊢[PRAAx] pw (num 8) j ≐ unit (num 3*j) :=
  (congrAp2 powF (.eqRefl j) (pw_numeral 2 3).eqSymm).eqTrans (pw_pow two (num 3) j)

private theorem scalar_lower (A : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] lower (radiusPoint one A) one A :=
  lower_from_representation _ _ _ _ _ hA hA (radius_represents one _ hA)
    (le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] A*A ≐ A*A*(one*one)).eqTrans
        (congrMul (.eqRefl _) (radius_numerator_norm one).eqSymm))
      (le_refl _))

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
  let v := radiusPoint one A
  have hA : Γ ⊢[PRAAx] le one A :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (Common.one_le_succ _)) hu
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      decay (multiplyBody residualBody) (var 0) (Syn.shift (pairT v y)) (Syn.shift N)) := by
    ipra_enter [hj] with [hN,he,hc,hu,hB,hp,hh,late,paid,small,hA] using
      [v,A,y,subst_radiusPoint,subst_pairError,subst_residualData,subst_zabs,subst_phasePrecisionFloor,
        subst_unit,subst_clockCost,subst_maxFrequency]
    ipra_scope j sh Δ
    let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
    let a' := w a
    let b' := w b
    let x := residualData (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (sh h) (sh u) a' b'
    let C := pairError (sh B)*sh u
    let D := sh N*pw (num 8) j
    let m := radiusPoint one C
    have oneMode (back : Bool) := row_rate back (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (sh B)
      (sh K) (sh t) (sh h) (sh u) j a' b' hN he hc hu hB hj hp hh late paid small
    have hT := Common.one_le_mul _ _ hN (unit_positive (Γ := Δ) (num 3*j))
    have hD : Δ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hN (GaussianFactorBudget.power_positive _ _ (by ipra_le!))
    have row := qsum_distance_add_same hT (oneMode false) (oneMode true)
    have sum := residual_at (Γ := Δ) (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (sh h) (sh u) j a' b'
    have raw : Δ ⊢[PRAAx] bounded (inst2 residualBody j x) C D :=
      bound_congr sum.eqSymm (by unfold C pairError; ipra_ring)
        (congrMul (.eqRefl _) (eighth_power j).eqSymm) row
    have scale := bounded_product m (inst2 residualBody j x) one C C D hA hD
      (radius_bounded one C hA) raw
    have close : Δ ⊢[PRAAx] le ((one*C)*D) (one*(C*D)) :=
      le_congr (by ipra_ring) (.eqRefl _) (le_refl _)
    have ready := bounded_radius_mono _ _ _ one D (Common.one_le_mul _ _ hA hD) hD close scale
    exact bound_congr (qsum_read_mul_left residualBody m j x (.eqRefl _)).eqSymm (.eqRefl _) (.eqRefl _) ready
  have folded := sum_bound_on (multiplyBody residualBody) K (pairT v y) N hN rows
  have read := qsum_compile_mul_left (Γ := Γ) v residualBody K y (.eqRefl (sum residualBody K y))
  have product := bound_congr (read.eqSymm.eqTrans (qmul_commutative v (sum residualBody K y)))
    (.eqRefl _) (.eqRefl _) folded
  have hn : Γ ⊢[PRAAx] le one (num 7*N) := Common.one_le_mul _ _ (by ipra_le!) hN
  have bound := cancel_bounded_product (sum residualBody K y) v _ _ _ (sum_canonical _ _ _) hn hA
    (scalar_lower A hA) product
  exact bound_congr (residual_fold p q N c e H h u K a b).eqSymm (.eqRefl _) (.eqRefl _) bound

#print axioms window_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHorizontalWindow
