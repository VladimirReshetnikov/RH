import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiAcrossWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizedComplexWindow

/-! A computed cutoff pays the change of center before division by
the actual complex displacement and origin normalization. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiAcrossQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiAcrossWindow (errorCap window_rate_at_reserve)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiNormalizedComplexWindow (complex_quotient)
open TerminalVacuumJacobiNormalizedLaw (scale)
open TerminalVacuumJacobiNormalizedVerticalQuotient (observationFloor)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiOriginApartUniform (cap cap_positive apart_at)
open TerminalVacuumJacobiVerticalArguments (displacement)
open TerminalVacuumJacobiVerticalIncrement (extent)
open TerminalVacuumJacobiVerticalRate (clockCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minimumIndex (N : PTm n) := num 8+binaryLength (N*N)

theorem cutoff_paid (N M : PTm n) (high : Γ ⊢[PRAAx] le (minimumIndex N) M) :
    Γ ⊢[PRAAx] le (num 8) M ⋏ le (N*N) (unit (num 6*M)) := by
  have h₀ : Γ ⊢[PRAAx] le (num 8) (minimumIndex N) := le_add_right _ _
  have h₁ : Γ ⊢[PRAAx] le (binaryLength (N*N)) (minimumIndex N) := le_add_left _ _
  have h₂ : Γ ⊢[PRAAx] le M (num 6*M) := by ipra_le!
  exact .andI (le_trans h₀ high)
    (le_trans (binary_length_correct (N*N)).andE₁ (unit_monotone (le_trans (le_trans h₁ high) h₂)))

/-- An upper bound on the inverse physical step pays the tail
independently of the representation denominator. -/
theorem relative_cutoff_paid (L N M u v : PTm n) (high : Γ ⊢[PRAAx] le (minimumIndex L) M)
    (step : Γ ⊢[PRAAx] le N (L*(u+v))) :
    Γ ⊢[PRAAx] le (num 8) M ⋏ le (N*N) (((u+v)*(u+v))*unit (num 6*M)) := by
  have cut := cutoff_paid L M high
  have paid := mul_le_mul_left ((u+v)*(u+v)) cut.andE₂
  exact .andI cut.andE₁ (le_trans (Common.mul_le_mul step step) (le_congr (by ipra_ring) (.eqRefl _) paid))

/-- The actual normalized complex quotient can pay the change of center
using the physical step size instead of its coordinate denominator. -/
theorem normalized_quotient_at_reserve (p q g k N d h H B M L u v : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (u+v)) (short : Γ ⊢[PRAAx] lt v N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (observationFloor N (succ M))) p)
    (hh : Γ ⊢[PRAAx] le (observationFloor N (succ M)) h)
    (clock : Γ ⊢[PRAAx] le (observationFloor N (succ M)) q)
    (qTail : Γ ⊢[PRAAx] le (num 6*succ M) q)
    (hg : Γ ⊢[PRAAx] le (phaseFloor n) g)
    (hk : Γ ⊢[PRAAx] le (gaussianClock (numerator d h) (denominator h) L) (unit k))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B (succ M)*(u+v)) N)
    (high : Γ ⊢[PRAAx] le (num 8) M)
    (cut : Γ ⊢[PRAAx] le (N*N) (((u+v)*(u+v))*unit (num 6*M))) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicValue p q g k N c e H (succ M) L a b
    let Y := holomorphicValue p q g k N c e H (succ M) L (a+ZT.ofNat u) (b+ZT.ofNat v)
    let D := qmul (scale g k c e L) (derivativeWindow p q N c e H h (succ M) a b)
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d h N u v)) (qsub Y X)) D
      ((two*(cap d*errorCap d B))*(u+v)) (num 7*N) := by
  intro c e X Y D
  let K := succ M
  let S := scale g k c e L
  let U := holomorphicWindow p q N c e H K (a+ZT.ofNat u) (b+ZT.ofNat v)
  let V := holomorphicWindow p q N c e H K a b
  let Z := displacement d h N u v
  let J := derivativeWindow p q N c e H h K a b
  have paid : Γ ⊢[PRAAx] le (clockCost N K) (unit (observationFloor N K)) :=
    (binary_length_correct (clockCost N K)).andE₁
  have localRate := window_rate_at_reserve p q N d h H B M (observationFloor N K) u v a b hN hd step short early late band
    hp hh clock qTail paid small high cut
  have norm := GaussianNameReciprocal.inverse_bound (normalizer g k c e (succ L)) (cap d) (cap_positive d)
    (apart_at d h g k L hd hg hk)
  have hD := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 7))
    (Common.one_le_mul _ _ hN hN)
  have scaled : Γ ⊢[PRAAx] qmul S (qmul Z J) ≐ qmul Z D :=
    (qmul_associative S Z J).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative S Z) (.eqRefl J)).eqTrans (qmul_associative Z S J))
  exact complex_quotient d h N u v (cap d*errorCap d B) X Y D hN step (qmul_canonical _ _)
    (distance_congr (multiplication_difference S U V).eqSymm scaled (by ipra_ring) (.eqRefl _)
      (distance_mul_left_one hD norm localRate))

/-- The actual normalized complex quotient requires only a short
vertical step. A computed cutoff covers its possible center change. -/
theorem normalized_quotient (p q g k N d h H B M L u v : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (u+v)) (short : Γ ⊢[PRAAx] lt v N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (observationFloor N (succ M))) p)
    (hh : Γ ⊢[PRAAx] le (observationFloor N (succ M)) h)
    (clock : Γ ⊢[PRAAx] le (observationFloor N (succ M)) q)
    (qTail : Γ ⊢[PRAAx] le (num 6*succ M) q)
    (hg : Γ ⊢[PRAAx] le (phaseFloor n) g)
    (hk : Γ ⊢[PRAAx] le (gaussianClock (numerator d h) (denominator h) L) (unit k))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B (succ M)*(u+v)) N)
    (high : Γ ⊢[PRAAx] le (minimumIndex N) M) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicValue p q g k N c e H (succ M) L a b
    let Y := holomorphicValue p q g k N c e H (succ M) L (a+ZT.ofNat u) (b+ZT.ofNat v)
    let D := qmul (scale g k c e L) (derivativeWindow p q N c e H h (succ M) a b)
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d h N u v)) (qsub Y X)) D
      ((two*(cap d*errorCap d B))*(u+v)) (num 7*N) := by
  have cut := cutoff_paid N M high
  have square := Common.one_le_mul _ _ step step
  have scaled : Γ ⊢[PRAAx] le (unit (num 6*M)) (((u+v)*(u+v))*unit (num 6*M)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ square)
  exact normalized_quotient_at_reserve p q g k N d h H B M L u v a b hN hd step short early late band hp hh
    clock qTail hg hk small cut.andE₁ (le_trans cut.andE₂ scaled)

#print axioms cutoff_paid
#print axioms relative_cutoff_paid
#print axioms normalized_quotient_at_reserve
#print axioms normalized_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiAcrossQuotient
