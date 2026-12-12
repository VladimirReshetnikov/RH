import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizedSignedQuotient

/-! The original finite signed quotient compares with the native Jacobi
derivative name at independently chosen observation precisions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNamedSignedQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_common_factor)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open TerminalVacuumJacobiAcrossWindow (errorCap)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiDerivativeName (nameF data name_at)
open TerminalVacuumJacobiDerivativeSchedule (paid ready_mono)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiNormalizedDerivativeCofinal (ready derivative)
open TerminalVacuumJacobiNormalizedSignedQuotient (normalized_quotient_at_reserve)
open TerminalVacuumJacobiNormalizedVerticalQuotient (observationFloor)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOriginApartUniform (cap)
open TerminalVacuumJacobiSignedGeometry (displacement size)
open TerminalVacuumJacobiVerticalIncrement (extent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A paid finite derivative observation approximates the native name. -/
theorem against_name (p q g k h N d H B K L E j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hE : Γ ⊢[PRAAx] le one E) (late : Γ ⊢[PRAAx] le E (unit j))
    (old : Γ ⊢[PRAAx] ready p q g k h N d H B K L E) :
    Γ ⊢[PRAAx] distanceBounded (derivative p q g k h N d H K L a b)
      (ap2 nameF j (data N d H B a b)) one E := by
  have later := ready_mono _ _ _ _ _ N d H B _ _ E (unit j) late (paid N d H B (unit j))
  have both := TerminalVacuumJacobiNormalizedDerivativeCofinal.cofinal p _ q _ g _ k _ h _ N d H B K _ L _ E zero
    a b hN hd band hE old later
  exact distance_congr (.eqRefl _) (name_at j N d H B a b).eqSymm (.eqRefl _) (.eqRefl _) both

/-- The signed finite quotient and the derivative name have an error
equal to the sum of the local quadratic remainder after division and
the independently requested derivative observation error. -/
theorem quotient_against_name (p q g k N d h H B M L E j : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) (short : Γ ⊢[PRAAx] lt (zabs v) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (observationFloor N (succ M))) p)
    (hh : Γ ⊢[PRAAx] le (observationFloor N (succ M)) h)
    (clock : Γ ⊢[PRAAx] le (observationFloor N (succ M)) q)
    (qTail : Γ ⊢[PRAAx] le (num 6*succ M) q)
    (hg : Γ ⊢[PRAAx] le (phaseFloor n) g)
    (hk : Γ ⊢[PRAAx] le (gaussianClock (numerator d h) (denominator h) L) (unit k))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B (succ M)*size u v) N)
    (high : Γ ⊢[PRAAx] le (num 8) M)
    (cut : Γ ⊢[PRAAx] le (N*N) (((size u v)*(size u v))*unit (num 6*M)))
    (hE : Γ ⊢[PRAAx] le one E) (hJ : Γ ⊢[PRAAx] le E (unit j))
    (paid : Γ ⊢[PRAAx] ready p q g k h N d H B (succ M) L E) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicValue p q g k N c e H (succ M) L a b
    let Y := holomorphicValue p q g k N c e H (succ M) L (a+u) (b+v)
    let R := (num 4*(cap d*errorCap d B))*size u v
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d h N u v)) (qsub Y X))
      (ap2 nameF j (data N d H B a b)) (R*E+num 7*N) ((num 7*N)*E) := by
  intro c e X Y R
  let D := num 7*N
  have hD := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 7)) hN
  have quot := normalized_quotient_at_reserve p q g k N d h H B M L a b u v hN hd step short
    early late band hp hh clock qTail hg hk small high cut
  have der := against_name p q g k h N d H B (succ M) L E j a b hN hd band hE hJ paid
  have joined := distance_triangle_common_factor _ _ _ R D one E one hD hE (le_refl one)
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _).eqSymm quot)
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _).eqSymm der)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold D; ipra_ring) (Common.mul_one_right _) joined

#print axioms against_name
#print axioms quotient_against_name

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNamedSignedQuotient
