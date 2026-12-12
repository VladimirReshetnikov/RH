import IPRADerivations.Foundations.SquareRootRelationalCandidates
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Core.OrderTactics

/-! The Gaussian's reciprocal scale can be rounded upward on an arbitrary
dyadic mesh. This gives a weaker Gaussian with an exactly squared rational
coefficient and an explicit bound on the added mass. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianScale

open_ipra
open LeanProofs.IPRA.Foundations.SquareRootRelationalCandidates (candidate candidate_lower candidate_upper)
open LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Upward square-root numerator at denominator `2^p`. -/
def scaleNumerator (H p : PTm n) := succ (candidate H one p)

/-- The squared reciprocal-scale correction is bounded at the same mesh.
The first inequality is exactly `U²/A² ≤ 1/H`. -/
theorem bounds (H p : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    let A := scaleNumerator H p
    let U := unit p
    Γ ⊢[PRAAx] le one A ⋏ le (H*(U*U)) (A*A) ⋏ le (A*A) (H*(U*(U+num 3))) := by
  intro A U
  let R := candidate H one p
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hR : Γ ⊢[PRAAx] le (R*R) (H*(U*U)) :=
    le_congr (by ipra_ring) (.eqRefl _) (candidate_lower H one p (le_refl one))
  have above : Γ ⊢[PRAAx] le (H*(U*U)) (A*A) :=
    le_congr (.eqRefl _) (by dsimp only [A,scaleNumerator]; ipra_ring) (candidate_upper H one p (le_refl one))
  have upper : Γ ⊢[PRAAx] le (R*R) ((H*U)*(H*U)) :=
    le_trans hR (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (H*(U*U)) hH))
  have term := Common.le_of_sq_le upper
  have HU := Common.one_le_mul H U hH hU
  refine .andI (Common.one_le_succ R) (.andI above ?_)
  ipra_le! with [hR,term,HU] using [A,scaleNumerator,R]

#print axioms bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianScale
