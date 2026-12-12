import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeNormalized
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! A single computed observation floor controls the vertical
difference quotient of the normalized holomorphic Jacobi window. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedVerticalQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianNameReciprocal (inverse_bound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiComplexSlope (betaSample)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow)
open TerminalVacuumJacobiVerticalRows (quotientWindow)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiVerticalIncrement (extent)
open TerminalVacuumJacobiVerticalRate (clockCost)
open TerminalVacuumJacobiVerticalWindow (pairError window_rate)
open TerminalVacuumJacobiNormalizedLaw (scale)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiOriginApartUniform (cap cap_positive apart_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observationFloor (N K : PTm n) := binaryLength (clockCost N K)

private theorem scale_quotient (p q g v N c e H K L u : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] qmul (scale g v c e L) (quotientWindow p q N c e H K u a b) ≐
      qmul (radiusPoint N u) (qsub (holomorphicValue p q g v N c e H K L a (b+ZT.ofNat u))
        (holomorphicValue p q g v N c e H K L a b)) := by
  let S := scale g v c e L
  let R := radiusPoint N u
  let U := holomorphicWindow p q N c e H K a (b+ZT.ofNat u)
  let V := holomorphicWindow p q N c e H K a b
  let D := qsub U V
  exact (qmul_associative S R D).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative S R) (.eqRefl D)).eqTrans
      ((qmul_associative R S D).eqTrans
        (qmul_congr (.eqRefl R) (multiplication_difference S U V).eqSymm)))

/-- The original normalization and the signed coefficient derivative
share the actual CM snapshot at any sufficiently late coefficient clock. -/
theorem vertical_rate (p q g v N d h H B K L u : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hu : Γ ⊢[PRAAx] le one u)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat u)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (observationFloor N K)) p)
    (hh : Γ ⊢[PRAAx] le (observationFloor N K) h)
    (clock : Γ ⊢[PRAAx] le (observationFloor N K) q)
    (hq : Γ ⊢[PRAAx] le (num 6*K) q)
    (hg : Γ ⊢[PRAAx] le (phaseFloor n) g)
    (hv : Γ ⊢[PRAAx] le (gaussianClock (numerator d h) (denominator h) L) (unit v))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B K*u) N)
    (centre : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient (b+ZT.ofNat u) N)) :
    let c := numerator d h
    let e := denominator h
    Γ ⊢[PRAAx] distanceBounded
      (qmul (radiusPoint N u) (qsub (holomorphicValue p q g v N c e H K L a (b+ZT.ofNat u))
        (holomorphicValue p q g v N c e H K L a b)))
      (qmul (betaSample d h) (qmul (scale g v c e L) (derivativeWindow p q N c e H h K a b)))
      (cap d*(num 8*(pairError d B*u))) (num 7*N) := by
  intro c e
  have clocks : Γ ⊢[PRAAx] le (clockCost N K) (unit (observationFloor N K)) :=
    (binary_length_correct (clockCost N K)).andE₁
  have localRate := window_rate p q N d h H B K (observationFloor N K) u a b
    hN hd hu early late band hp hh clock hq clocks small centre
  have norm := inverse_bound (normalizer g v c e (succ L)) (cap d) (cap_positive d)
    (apart_at d h g v L hd hg hv)
  have hD : Γ ⊢[PRAAx] le one (num 7*N) :=
    Common.one_le_mul _ _ (by ipra_le!) hN
  let S := scale g v c e L
  let Z := betaSample d h
  let D := derivativeWindow p q N c e H h K a b
  have scaleDerivative : Γ ⊢[PRAAx] qmul S (qmul Z D) ≐ qmul Z (qmul S D) :=
    (qmul_associative S Z D).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative S Z) (.eqRefl D)).eqTrans (qmul_associative Z S D))
  exact distance_congr (scale_quotient p q g v N c e H K L u a b) scaleDerivative (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hD norm localRate)

#print axioms vertical_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedVerticalQuotient
