import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSumScale

/-! Absorb the truncated series for a divisible error into one computed integral vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetExponential (divisor subst_divisor factorialCost subst_factorialCost
  scales rootExponent subst_rootExponent)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthResidueSums (weightedVector)

variable {Γ : List (Fm PTm 1)}

/-- Compute the integral contribution to one coefficient of the
truncated exponential. A gives that coefficient in each power of
the residual series, including the zeroth power. -/
def correctionSum (p k F R S X U C H : PTm 1) (A : PTm 2) :=
  weightedVector one (integralError p k F R S X U C A) (pw p k) F (succ H) (var 0)

theorem absorb_sum (p k F R S X U D I C d H : PTm 1) (A : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (H+H) d) :
    let q := pw p k
    Γ ⊢[PRAAx] weightedVector one (clearedError p k F R S X I d A) q F (succ H) (var 0) ≐
      scalarVector q F (pw p d) (correctionSum p k F R S X U C H A) := by
  intro q
  refine sum_scale _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  rw [source_index,source_index]
  exact absorb_through p k F R S X U D I C d H A hp hs hq hF hR root h

#print axioms absorb_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
