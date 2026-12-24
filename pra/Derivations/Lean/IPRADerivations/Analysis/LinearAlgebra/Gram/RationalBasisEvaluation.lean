import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitOrder
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitivePowerPeriod

/-! # Evaluating a power basis at a root of exact order

One vanishing orbit gives the period of the generator and the missing
column of the evaluation row. The stride lies below the order because
the dimension is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primitivePeriod primitive_period_nontrivial)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power subst_power orbitSum power_mul)
open RationalMatrixAlgebra
open RationalMatrixValuation (actsLeft period_of_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q w E h s m : PTm n}

theorem basis_period (vanish : Γ ⊢[PRAAx]
    matEq (orbitSum (power (entry E one) h s) h (succ m)) (zeroMat h h) h h) :
    Γ ⊢[PRAAx] matEq (power (entry E one) h (s*succ m)) (identityMat h) h h := by
  ipra_rw [mul_comm s (succ m)] using [subst_matEq,subst_power]
  exact matEq_trans (matEq_symm (power_mul _ _ _ _)) (period_of_sum vanish)

theorem basis_evaluation (hq : Γ ⊢[PRAAx] prime q) (basis : Γ ⊢[PRAAx] powerBasis E h)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*m) (hh : Γ ⊢[PRAAx] lt one h)
    (vanish : Γ ⊢[PRAAx] matEq (orbitSum (power (entry E one) h s) h (succ m)) (zeroMat h h) h h)
    (root : Γ ⊢[PRAAx] primitivePeriod q w (s*succ m)) :
    Γ ⊢[PRAAx] actsLeft q one (entry E one) (evaluationRow w h) h one w := by
  refine evaluation_action hq (generator_cyclic basis) hs (dim.eqTrans (mul_comm s m))
    vanish ((rem_of_eq (pw_pow w s (succ m))).eqTrans root.andE₁) ?_
  refine primitive_period_nontrivial root hs ?_
  ipra_rw [mul_succ,← dim]
  ipra_le! with [hh]

#print axioms basis_period
#print axioms basis_evaluation

end LeanProofs.IPRA.Analysis.RationalMetricGraph
