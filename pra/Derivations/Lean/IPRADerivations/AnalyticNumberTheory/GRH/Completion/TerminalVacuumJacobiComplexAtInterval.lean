import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizedComplexWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientInterval

/-! The literal complex difference quotient uses the same finite
origin-normalized Jacobi derivative throughout the quotient interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiComplexAtInterval

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiNormalizedComplexWindow (normalized_increment complex_quotient)
open TerminalVacuumJacobiNormalizedLaw (scale)
open TerminalVacuumJacobiNormalizedVerticalQuotient (observationFloor)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOriginApartUniform (cap)
open TerminalVacuumJacobiQuotientInterval (stays)
open TerminalVacuumJacobiVerticalArguments (displacement)
open TerminalVacuumJacobiVerticalIncrement (extent)
open TerminalVacuumJacobiVerticalWindow (pairError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The origin-normalized quotient has an explicit error radius
proportional to the physical step, with a finite interval guard. -/
theorem normalized_quotient (p q g k N d h H B K L u v : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (u+v))
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (observationFloor N K)) p)
    (hh : Γ ⊢[PRAAx] le (observationFloor N K) h)
    (clock : Γ ⊢[PRAAx] le (observationFloor N K) q)
    (qTail : Γ ⊢[PRAAx] le (num 6*K) q)
    (hg : Γ ⊢[PRAAx] le (phaseFloor n) g)
    (hk : Γ ⊢[PRAAx] le (gaussianClock (numerator d h) (denominator h) L) (unit k))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B K*(u+v)) N)
    (room : Γ ⊢[PRAAx] lt (remainder b N+v) N) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicValue p q g k N c e H K L a b
    let Y := holomorphicValue p q g k N c e H K L (a+ZT.ofNat u) (b+ZT.ofNat v)
    let D := qmul (scale g k c e L) (derivativeWindow p q N c e H h K a b)
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d h N u v)) (qsub Y X)) D
      ((two*(cap d*(num 8*pairError d B)))*(u+v)) (num 7*N) := by
  intro c e X Y D
  let A := cap d*(num 8*pairError d B)
  have inc := normalized_increment p q g k N d h H B K L u v a b hN hd step early late band hp hh
    clock qTail hg hk small (stays N v b hN room)
  exact complex_quotient d h N u v A X Y D hN step (qmul_canonical _ _)
    (distance_congr (.eqRefl _) (.eqRefl _) (by unfold A; ipra_ring) (.eqRefl _) inc)

#print axioms normalized_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiComplexAtInterval
