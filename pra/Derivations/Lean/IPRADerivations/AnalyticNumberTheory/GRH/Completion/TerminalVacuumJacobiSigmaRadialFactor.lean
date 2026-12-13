import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaRelativeSample
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayGlobalIncrement

/-! Isolate the common leading radial sample in the derivative tail.
A fixed damping offset is retained in the leading value and cancels
from the relative reciprocal-exponential argument. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRadialFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayFactorBounds (original_decay_matches_reciprocal)
open GaussianEulerDecayGlobalIncrement (observation_bound product_observation)
open GaussianEulerDecayMesh (observation observation_numerator_congr observation_rescale)
open GaussianNameEquivalence (cross_diagonal_at cross_symm)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open TerminalVacuumJacobiOrigin (time timeDenominator)
open TerminalVacuumJacobiOriginSchedule (denominator_positive)
open TerminalVacuumJacobiSigmaDerivativeDecay (relative_exponent)
open TerminalVacuumJacobiSigmaRelativeSample (relativeNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leading (p c d S : PTm n) := observation (S+time c zero) (timeDenominator d) p

/-- The literal damped Gaussian tail factors through its leading
sample and the actual relative reciprocal exponential, with an
observation error independent of the mode and damping offset. -/
theorem factor_at (p c d S k : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hscale : Γ ⊢[PRAAx] le (two*d) c) :
    Γ ⊢[PRAAx] distanceBounded (observation (S+time c (succ k)) (timeDenominator d) p)
      (qmul (leading p c d S) (TerminalVacuumJacobiSigmaRelativeSample.observation p c d k)) (num 14) (unit p) := by
  let R := relativeNumerator c k
  let D := timeDenominator d
  let A := S+time c zero
  let B := S+time c (succ k)
  have hD := denominator_positive d hd
  have hU := unit_positive (Γ := Γ) p
  have order := relative_exponent c d k hscale
  have split : Γ ⊢[PRAAx] time c (succ k) ≐ time c zero+R :=
    eq_add_of_le (le_trans (le_add_right _ _) order)
  have cleared : Γ ⊢[PRAAx] A*D+R*D ≐ B*D := by
    exact (by unfold A; ipra_ring : Γ ⊢[PRAAx] A*D+R*D ≐ (S+(time c zero+R))*D).eqTrans
      (congrMul (congrAdd (.eqRefl S) split.eqSymm) (.eqRefl D))
  have read := (observation_numerator_congr _ _ (D*D) p cleared).eqTrans (observation_rescale B D D p hD hD)
  have product := distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) (product_observation p A D R D hD hD)
  have alt := cross_diagonal_at p (cross_symm _ _ _ _ (original_decay_matches_reciprocal R D R hD))
  have compare := distance_mul_left_one hU (observation_bound p A D hD) alt
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU product compare)

#print axioms factor_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRadialFactor
