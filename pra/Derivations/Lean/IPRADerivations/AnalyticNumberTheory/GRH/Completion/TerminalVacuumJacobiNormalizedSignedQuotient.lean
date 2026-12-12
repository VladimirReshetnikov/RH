import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiAcrossQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedOriginalWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedQuotient

/-! The signed complex quotient of the actual origin-normalized finite Jacobi section. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedSignedQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootSchedule (binary_length_correct)
open TerminalVacuumJacobiAcrossQuotient (minimumIndex cutoff_paid)
open TerminalVacuumJacobiAcrossWindow (errorCap)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiNormalizedLaw (scale)
open TerminalVacuumJacobiNormalizedVerticalQuotient (observationFloor)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiOriginApartUniform (cap cap_positive apart_at)
open TerminalVacuumJacobiSignedGeometry (displacement size)
open TerminalVacuumJacobiSignedOriginalWindow (window_rate)
open TerminalVacuumJacobiSignedQuotient (signed_quotient)
open TerminalVacuumJacobiVerticalIncrement (extent)
open TerminalVacuumJacobiVerticalRate (clockCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- An upper bound on the inverse physical step pays the tail
independently of the representation denominator. -/
theorem relative_cutoff_paid (L N M : PTm n) (u v : ZT n) (high : Γ ⊢[PRAAx] le (minimumIndex L) M)
    (step : Γ ⊢[PRAAx] le N (L*(size u v))) :
    Γ ⊢[PRAAx] le (num 8) M ⋏ le (N*N) (((size u v)*(size u v))*unit (num 6*M)) := by
  have cut := cutoff_paid L M high
  have paid := mul_le_mul_left ((size u v)*(size u v)) cut.andE₂
  exact .andI cut.andE₁ (le_trans (Common.mul_le_mul step step) (le_congr (by ipra_ring) (.eqRefl _) paid))

/-- The actual normalized signed quotient uses the actual displacement, including
negative or mixed coordinate steps across one center boundary. -/
theorem normalized_quotient_at_reserve (p q g k N d h H B M L : PTm n) (a b u v : ZT n)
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
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B (succ M)*(size u v)) N)
    (high : Γ ⊢[PRAAx] le (num 8) M)
    (cut : Γ ⊢[PRAAx] le (N*N) (((size u v)*(size u v))*unit (num 6*M))) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicValue p q g k N c e H (succ M) L a b
    let Y := holomorphicValue p q g k N c e H (succ M) L (a+u) (b+v)
    let D := qmul (scale g k c e L) (derivativeWindow p q N c e H h (succ M) a b)
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d h N u v)) (qsub Y X)) D
      ((num 4*(cap d*errorCap d B))*(size u v)) (num 7*N) := by
  intro c e X Y D
  let K := succ M
  let S := scale g k c e L
  let U := holomorphicWindow p q N c e H K (a+u) (b+v)
  let V := holomorphicWindow p q N c e H K a b
  let Z := displacement d h N u v
  let J := derivativeWindow p q N c e H h K a b
  have paid : Γ ⊢[PRAAx] le (clockCost N K) (unit (observationFloor N K)) :=
    (binary_length_correct (clockCost N K)).andE₁
  have localRate := window_rate p q N d h H B M (observationFloor N K) a b u v hN hd step short early late band
    hp hh clock qTail paid small high cut
  have norm := GaussianNameReciprocal.inverse_bound (normalizer g k c e (succ L)) (cap d) (cap_positive d)
    (apart_at d h g k L hd hg hk)
  have hD := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 7))
    (Common.one_le_mul _ _ hN hN)
  have scaled : Γ ⊢[PRAAx] qmul S (qmul Z J) ≐ qmul Z D :=
    (qmul_associative S Z J).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative S Z) (.eqRefl J)).eqTrans (qmul_associative Z S J))
  exact signed_quotient d h N (cap d*errorCap d B) X Y D u v hN hd step (qmul_canonical _ _)
    (distance_congr (multiplication_difference S U V).eqSymm scaled (by ipra_ring) (.eqRefl _)
      (distance_mul_left_one hD norm localRate))

#print axioms relative_cutoff_paid
#print axioms normalized_quotient_at_reserve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedSignedQuotient
