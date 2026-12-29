import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.LiftedRootPowerSum

/-! # Power basis evaluation at arbitrary precision

The orbit relation determines the last column whenever the corresponding
geometric sum vanishes. A primitive root in the residue field supplies
such a sum at every precision by the finite Teichmüller lift. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primitivePeriod primitive_period_nontrivial
  teichmullerPower dvd_teichmuller_root_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power orbitSum)
open RationalMatrixAlgebra (matEq)
open RationalMatrixValuation (actsLeft)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k w E h s b : PTm n}

theorem basis_evaluation_of_sum (hp : Γ ⊢[PRAAx] prime p) (basis : Γ ⊢[PRAAx] powerBasis E h)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*b)
    (vanish : Γ ⊢[PRAAx] matEq (orbitSum (power (entry E one) h s) h (succ b)) (zeroMat h h) h h)
    (sum : Γ ⊢[PRAAx] dvd (pw p k) (gd one (pw w s) (succ b))) :
    Γ ⊢[PRAAx] actsLeft p k (entry E one) (evaluationRow w h) h one w := by
  have cols := generator_cyclic basis
  exact evaluation_action_of_last hp cols
    (evaluation_last_of_sum hp cols hs (dim.eqTrans (mul_comm s b)) vanish sum)

theorem basis_evaluation_lifted (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (basis : Γ ⊢[PRAAx] powerBasis E h) (hs : Γ ⊢[PRAAx] le one s)
    (dim : Γ ⊢[PRAAx] h ≐ s*b) (hh : Γ ⊢[PRAAx] lt one h)
    (vanish : Γ ⊢[PRAAx] matEq (orbitSum (power (entry E one) h s) h (succ b)) (zeroMat h h) h h)
    (root : Γ ⊢[PRAAx] primitivePeriod p w (s*succ b)) :
    let v := teichmullerPower p k w
    Γ ⊢[PRAAx] actsLeft p k (entry E one) (evaluationRow v h) h one v := by
  refine basis_evaluation_of_sum hp basis hs dim vanish
    (dvd_teichmuller_root_sum k hp root.andE₁ (primitive_period_nontrivial root hs ?_))
  ipra_rw [mul_succ,← dim]
  ipra_le! with [hh]

#print axioms basis_evaluation_of_sum
#print axioms basis_evaluation_lifted

end LeanProofs.IPRA.Analysis.RationalMetricGraph
