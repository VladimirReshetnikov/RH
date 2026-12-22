import IPRADerivations.Algebra.FiniteSeries.GeometricQuotientZero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCollisionScale

/-! # A vanishing collision sum covers every early column -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps)
open LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum (skipped_of_scaled_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

theorem covered_of_collision_zero (L V : PTm n) (ok : Γ ⊢[PRAAx] a.valid)
    (off : Γ ⊢[PRAAx] a.collisions ≐ zero) :
    Γ ⊢[PRAAx] a.earlyCovered L V :=
  skipped_of_scaled_zero (pB collisionMatrix)
    (collisionRows a.p a.q a.D a.places a.x a.N a.b a.marks
      (positiveGaps a.branch.step (succ a.t)) (succ a.t))
    (a.p*L) V a.p a.branch.step (succ a.t) a.branch.step
    (a.branch.ratio a.p ok.andE₁).andE₁ off

#print axioms covered_of_collision_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
