import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluatedOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticConjugates
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticLift

/-! # Trace-one quadratic orders at split primes

When q = 2dt + 1, a square root of −d modulo q lifts to every
precision. Dividing one plus this root by two gives the evaluation
point for the quadratic basis. No further period is required. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticNewton
  (square_at_precision power_progression root_of_conjugates)
open LeanProofs.IPRA.Algebra.PowerDifference (gd)
open RationalSplitColumn (quadratic_eigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q c d t x i j a b : PTm n}

theorem evaluated_quadratic (hq : Γ ⊢[PRAAx] prime q)
    (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c)
    (prog : Γ ⊢[PRAAx] q ≐ two*d*t+one) (seed : Γ ⊢[PRAAx] dvd q (x*x+d))
    (v : Γ ⊢[PRAAx] (RationalQuadratic.tables c d i j a b).valid) :
    EvaluatedOrder Γ q one (RationalQuadratic.tables c d i j a b) := by
  refine ⟨v,standard_unit (A := RationalQuadratic.tables c d i j a b) v.andE₁ rfl,le_refl one,?_⟩
  intro k _ _
  have sq := square_at_precision k hq prog seed
  have pos := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hq.andE₁) k)
  have half : Γ ⊢[PRAAx] two*(one+d*(t*gd q one k)) ≐ pw q k+one := by
    ipra_lc - natEq (power_progression k prog)
  exact ⟨_,quadratic_eigenrow hq (root_of_conjugates disc pos half sq)⟩

#print axioms evaluated_quadratic

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
