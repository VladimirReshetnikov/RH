import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMeanCorrectionPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSignedLocalMean

/-! Add the original positive mean correction's finite expansion to the
complete local character polynomial, with both errors paid at the same
physical mesh denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCorrectedLocalPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate qadd)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPolynomialBuffers (added added_evaluation added_length)
open GaussianRationalPowerDifference (distance_refl_zero)
open PrimeRemainderSignedLocalMean
  (meanCorrection meanFactor mean_factor_bound normalizedObservation normalizedPolynomial
    normalized_polynomial_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correctedPolynomial (q d J L sBase sTwist a g K : PTm n) : PTm n :=
  added (normalizedPolynomial q d J L sBase sTwist a g K)
    (PrimeRemainderMeanCorrectionPolynomial.polynomial (meanFactor q) (pw a (num 3)) g K) (succ K)

theorem corrected_polynomial_length (q d J L sBase sTwist a g K : PTm n) :
    Γ ⊢[PRAAx] length (correctedPolynomial q d J L sBase sTwist a g K) ≐ succ K :=
  added_length _ _ _

/-- Replace the exact mean correction in the normalized finite local
comparison by a polynomial of the same order. -/
theorem absorb_mean_correction (q d J L sBase sTwist a g S j T K E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j T)
    (hLocal : Γ ⊢[PRAAx] distanceBounded (normalizedObservation q d J L sBase sTwist a g S j)
      (qadd (evaluate (normalizedPolynomial q d J L sBase sTwist a g K) (radiusPoint j S))
        (meanCorrection q a g S j)) E (pw S (succ K))) : Γ ⊢[PRAAx]
    distanceBounded (normalizedObservation q d J L sBase sTwist a g S j)
      (evaluate (correctedPolynomial q d J L sBase sTwist a g K) (radiusPoint j S))
      (E+pw T (succ K)) (pw S (succ K)) := by
  let x := radiusPoint j S
  let D := pw S (succ K)
  let P := normalizedPolynomial q d J L sBase sTwist a g K
  let R := PrimeRemainderMeanCorrectionPolynomial.polynomial (meanFactor q) (pw a (num 3)) g K
  have hD := pw_one_le hS (succ K)
  have err : Γ ⊢[PRAAx] distanceBounded (evaluate R x) (meanCorrection q a g S j) (pw T (succ K)) D :=
    PrimeRemainderMeanCorrectionPolynomial.correction_tail (meanFactor q) (pw a (num 3)) g S j T K
      (pw_one_le ha _) hS hj (mean_factor_bound q hq)
  have step := sum_distance _ _ _ _ _ _ _ hD (distance_refl_zero (evaluate P x) D hD)
    (distance_symmetric _ _ _ D hD err)
  have hEval := added_evaluation (Γ := Γ) P R (succ K) x (normalized_polynomial_length q d J L sBase sTwist a g K)
    (PrimeRemainderMeanCorrectionPolynomial.polynomial_length (meanFactor q) (pw a (num 3)) g K)
  exact distance_triangle_same _ _ _ _ _ D hD hLocal
    (distance_congr (.eqRefl _) hEval.eqSymm (zero_add _) (.eqRefl _) step)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCorrectedLocalPolynomial
