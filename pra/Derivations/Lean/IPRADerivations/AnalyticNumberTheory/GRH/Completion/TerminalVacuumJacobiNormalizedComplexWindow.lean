import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiComplexWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDisplacementControl
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizedVerticalQuotient

/-! The joint complex step uses the independently paid origin
normalizer and its actual reciprocal, on the same snapshot. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedComplexWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalLowerBounds (reciprocal_identity_of_lower)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRootSchedule (binary_length_correct)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiComplexWindow (window_rate)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow)
open TerminalVacuumJacobiDisplacementControl (displacement_lower)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiNormalizedLaw (scale)
open TerminalVacuumJacobiNormalizedVerticalQuotient (observationFloor)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiOriginApartUniform (cap cap_positive apart_at)
open TerminalVacuumJacobiVerticalArguments (displacement)
open TerminalVacuumJacobiVerticalIncrement (extent)
open TerminalVacuumJacobiVerticalRate (clockCost)
open TerminalVacuumJacobiVerticalWindow (pairError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The normalized value has a uniform quadratic remainder against
the native derivative for a simultaneous coordinate increment. -/
theorem normalized_increment (p q g k N d h H B K L u v : PTm n) (a b : ZT n)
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
    (centre : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient (b+ZT.ofNat v) N)) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicValue p q g k N c e H K L a b
    let Y := holomorphicValue p q g k N c e H K L (a+ZT.ofNat u) (b+ZT.ofNat v)
    let D := qmul (scale g k c e L) (derivativeWindow p q N c e H h K a b)
    Γ ⊢[PRAAx] distanceBounded (qsub Y X) (qmul (displacement d h N u v) D)
      (cap d*(num 8*(pairError d B*((u+v)*(u+v))))) (num 7*(N*N)) := by
  intro c e X Y D
  let S := scale g k c e L
  let U := holomorphicWindow p q N c e H K (a+ZT.ofNat u) (b+ZT.ofNat v)
  let V := holomorphicWindow p q N c e H K a b
  let Z := displacement d h N u v
  let J := derivativeWindow p q N c e H h K a b
  have paid : Γ ⊢[PRAAx] le (clockCost N K) (unit (observationFloor N K)) :=
    (binary_length_correct (clockCost N K)).andE₁
  have localRate := window_rate p q N d h H B K (observationFloor N K) u v a b hN hd step early late band
    hp hh clock qTail paid small centre
  have norm := GaussianNameReciprocal.inverse_bound (normalizer g k c e (succ L)) (cap d) (cap_positive d)
    (apart_at d h g k L hd hg hk)
  have hD := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 7))
    (Common.one_le_mul _ _ hN hN)
  have scaled : Γ ⊢[PRAAx] qmul S (qmul Z J) ≐ qmul Z D :=
    (qmul_associative S Z J).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative S Z) (.eqRefl J)).eqTrans (qmul_associative Z S J))
  exact distance_congr (multiplication_difference S U V).eqSymm scaled (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hD norm localRate)

/-- Cancelling the actual complex displacement pays at most twice
the reciprocal of the summed physical coordinates. -/
theorem complex_quotient (d h N u v A X Y D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (step : Γ ⊢[PRAAx] le one (u+v))
    (hD : Γ ⊢[PRAAx] canonical D)
    (inc : Γ ⊢[PRAAx] distanceBounded (qsub Y X) (qmul (displacement d h N u v) D)
      (A*((u+v)*(u+v))) (num 7*(N*N))) :
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d h N u v)) (qsub Y X)) D
      ((two*A)*(u+v)) (num 7*N) := by
  let Z := displacement d h N u v
  let V := reciprocal Z
  let m := u+v
  have twoN := Common.one_le_mul _ _ Common.one_le_two hN
  have h7 : Γ ⊢[PRAAx] le one (num 7) := by ipra_le!
  have Q := Common.one_le_mul _ _ h7 (Common.one_le_mul _ _ hN hN)
  have lower := displacement_lower d h N u v hN
  have norm := GaussianRationalLowerBounds.inverse_bound Z m (two*N) step twoN lower
  have inverse := reciprocal_identity_of_lower Z m (two*N) step twoN lower
  have e : Γ ⊢[PRAAx] qmul V Z ≐ GaussianRationalReciprocal.qone := (qmul_commutative V Z).eqTrans inverse
  have cancel : Γ ⊢[PRAAx] qmul V (qmul Z D) ≐ D :=
    (qmul_associative V Z D).eqSymm.eqTrans ((qmul_congr e (.eqRefl D)).eqTrans
      ((qmul_commutative GaussianRationalReciprocal.qone D).eqTrans (qmul_one_right D hD)))
  have scaled := distance_congr (.eqRefl _) cancel (.eqRefl _) (.eqRefl _) (distance_mul_left step Q norm inc)
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ step Q) (Common.one_le_mul _ _ h7 hN)
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) scaled

#print axioms normalized_increment
#print axioms complex_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedComplexWindow
