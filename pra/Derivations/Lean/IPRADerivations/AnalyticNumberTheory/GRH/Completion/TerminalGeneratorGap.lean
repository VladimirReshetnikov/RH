import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorCover
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! Transfer separation to matched samples. The two errors cost
2/R. If the original gap is at least 1/Q and 2Q < R, a gap of
1/((2Q+1)Q) survives, with no change to the trace precision. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorGap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNamedDifference (difference_distance)
open GaussianNameReciprocal (lower)
open GaussianRationalDistanceOrder (distance_radius_mono reversed_difference)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalLowerBounds (lower_to_cleared lower_from_representation lower_congr)
open GaussianRationalMetric (qsub qnegative_represents distanceBounded)
open GaussianRationalWeightedApartness (lower_after_relative_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def divisor (Q : PTm n) := succ (two*Q)*Q

ipra_subst divisor

theorem positive (Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le one (divisor Q) :=
  Common.one_le_mul _ _ (Common.one_le_succ _) hQ

theorem reverse (x y Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (low : Γ ⊢[PRAAx] lower (qsub x y) Q) :
    Γ ⊢[PRAAx] lower (qsub y x) Q := by
  let z := qsub x y
  have rep := qnegative_represents z (rawGaussian z) (rawDen z) (raw_represents (Γ := Γ) z)
  have b := lower_to_cleared z (rawGaussian z) (rawDen z) one Q (raw_den_positive z) hQ
    (raw_represents z) low
  exact lower_congr (reversed_difference x y) (.eqRefl _) (.eqRefl _)
    (lower_from_representation _ _ _ _ _ (raw_den_positive z) hQ rep
      (le_congr (.eqRefl _) (congrMul (.eqRefl _) (ComplexLogarithmRemainder.normSq_neg _)).eqSymm b))

theorem transport (x y X Y Q R : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (late : Γ ⊢[PRAAx] lt (two*Q) R)
    (low : Γ ⊢[PRAAx] lower (qsub x y) Q)
    (a : Γ ⊢[PRAAx] distanceBounded x X one R)
    (b : Γ ⊢[PRAAx] distanceBounded y Y one R) :
    Γ ⊢[PRAAx] lower (qsub X Y) (divisor Q) := by
  have hR := le_trans (Common.one_le_succ _) late
  have e := difference_distance _ _ _ _ _ _ _ hR a b
  exact lower_after_relative_error _ _ one Q (two*Q) hQ
    (Common.one_le_mul _ _ Common.one_le_two hQ) low
    (distance_radius_mono _ _ _ _ _ _ hR (positive Q hQ)
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (two*Q) late)) e)

#print axioms reverse
#print axioms transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorGap
