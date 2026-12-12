import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeParitySign
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussNorm
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! At the original twist class the Gauss basis has the signed
quadratic relation required by the relative field. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussSquare

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootConjugateComplement (conjugateBudget innerProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision separationDenominator)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMatrixFiniteSums (minusOne)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalNormSquareTransport (value)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed)
open TerminalVacuumQuadraticGaussBasis (gauss_bound radius sample basis_read)
open TerminalVacuumQuadraticGaussReflection (reflected)
open TwistPrimeResidues (half_at_class)
open TwistThetaNativeParitySign (quadratic_minus_one)
open TwistThetaOrdinaryGaussNorm (ordinary_gauss_norm_square)
open TwistThetaOrdinaryGaussRows (gaussSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareBudget (d : PTm n) :=
  radius d*(d*conjugateBudget)+(d*(d*innerProductBudget)+d*cyclicProductBudget*separationDenominator d)

/-- The original Gauss sample squares to an observation of the
negative twist prime, with an explicit cofinal error. -/
theorem signed_square (d p t : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (sep : Γ ⊢[PRAAx] le (separationPrecision d) t)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (gaussSum d p) (gaussSum d p))
      (qnegative (embed (fraction d one))) (squareBudget d) (unit t) := by
  let G := gaussSum d p
  let D := unit t
  let W := qmul G G
  let B := embed (fraction d one)
  have positive := le_trans Common.one_le_two hd.andE₁
  have odd := (half_at_class d class7).andE₂
  have reflection := reflected d p t hd odd late
  have sign := quadratic_minus_one d hd class7
  have neg : Γ ⊢[PRAAx] qmul G minusOne ≐ qnegative G := by
    unfold minusOne
    ipra_gauss_eq with [GaussianRationalFiniteSum.sum_canonical TwistThetaOrdinaryGaussRows.gaussBody d (pairT d p)]
  have negativeW : Γ ⊢[PRAAx] qmul G (qmul G (TwistThetaCandidateReadback.primeCharacter d (monus d one))) ≐ qnegative W := by
    exact (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) sign).eqTrans neg)).eqTrans
      (show Γ ⊢[PRAAx] qmul G (qnegative G) ≐ qnegative W by ipra_gauss_eq)
  have weighted := distance_mul_left_one (unit_positive t) (gauss_bound d p positive) reflection
  have e : Γ ⊢[PRAAx] distanceBounded (qnegative W) (value G) (radius d*(d*conjugateBudget)) D :=
    distance_congr negativeW (.eqRefl _) (.eqRefl _) (.eqRefl _) weighted
  have total : Γ ⊢[PRAAx] distanceBounded (qnegative W) B (squareBudget d) D :=
    distance_triangle_same _ _ _ _ _ _ (unit_positive t) e (ordinary_gauss_norm_square d p t hd odd sep late)
  have involution : Γ ⊢[PRAAx] qnegative (qnegative W) ≐ W := by
    ipra_gauss_eq with [qmul_canonical G G]
  exact distance_congr involution (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianEulerExponentCompactBounds.negative_distance _ _ _ _ (unit_positive t) total)

/-- The same relation holds for the literal quadratic component in the
common phase order used by the mixed generator packet. -/
theorem basis_signed_square (d P p t : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hP : Γ ⊢[PRAAx] le one P) (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (sep : Γ ⊢[PRAAx] le (separationPrecision d) t)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (sample d P p) (sample d P p))
      (qnegative (embed (fraction d one))) (squareBudget d) (unit t) := by
  have e := basis_read d P p (le_trans Common.one_le_two hd.andE₁) hP
  exact distance_congr (qmul_congr e.eqSymm e.eqSymm) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (signed_square d p t hd class7 sep late)

/-- Fund the signed relation at any positive requested denominator. -/
def squareClock (d D : PTm n) :=
  phasePrecisionFloor (separationPrecision d+binaryLength (squareBudget d*D))

theorem signed_square_paid (d p D : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) (hD : Γ ⊢[PRAAx] le one D)
    (late : Γ ⊢[PRAAx] le (squareClock d D) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (gaussSum d p) (gaussSum d p))
      (qnegative (embed (fraction d one))) one D := by
  let t := separationPrecision d+binaryLength (squareBudget d*D)
  have raw := signed_square d p t hd class7 (le_add_right _ _) late
  have paid : Γ ⊢[PRAAx] le (squareBudget d*D) (unit t) :=
    le_trans (binary_length_correct _).andE₁
      (GaussianExponentialReference.unit_monotone (le_add_left _ _))
  ipra_radius_mono raw with [unit_positive t,hD]

#print axioms signed_square
#print axioms basis_signed_square
#print axioms signed_square_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussSquare
