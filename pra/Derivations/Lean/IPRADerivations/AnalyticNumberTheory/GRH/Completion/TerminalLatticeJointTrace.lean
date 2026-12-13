import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksSingle

/-! Mixed power traces in a common integral model. The two
actions can be arbitrary and their exponents are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedPAdicIntegrality (qIntegral qDivisibleTerms qDivisible_sum subst_qDivisible matIntegral_matId)
open SpreadMatrixTrace (tr diagonal diagonal_at trace_eq cyclic)
open SpreadCodedMatrixAlgebra (same_refl rightMap_canonical rightMap_id_left)
open TerminalLatticePolynomial (power subst_power power_zero power_succ inversePair mapped compose
  change_power recover)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def word (A W s i j : PTm n) :=
  rightMap (power A s i) (power W s j) s s s

def mixed (A W s i j : PTm n) := tr (word A W s i j) s

ipra_subst word
ipra_subst mixed [SpreadMatrixTrace.subst_tr]

theorem integral_power (p A s i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matIntegral p A s s) :
    Γ ⊢[PRAAx] matIntegral p (power A s i) s s := by
  ipra_binduct_upto i using [subst_matIntegral,subst_power]
  · ipra_rw [power_zero] using [subst_matIntegral]
    exact matIntegral_matId _ _ hp
  · ipra_step [ih,_hi] with [hp,h] using [Fermat.subst_prime,subst_matIntegral,subst_power]
    ipra_rw [power_succ] using [subst_matIntegral]
    exact matIntegral_rightMap hp h ih

theorem integral_trace (p A s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matIntegral p A s s) :
    Γ ⊢[PRAAx] qIntegral p (tr A s) := by
  refine qDivisible_sum diagonal s A hp ?_
  unfold qDivisibleTerms
  ipra_enter [hi] with [h] using [subst_matIntegral,subst_qDivisible]
  rw [diagonal_at]
  exact matDivisible_at h hi hi

theorem integral_mixed (p A W s i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] matIntegral p A s s) (w : Γ ⊢[PRAAx] matIntegral p W s s) :
    Γ ⊢[PRAAx] qIntegral p (mixed A W s i j) :=
  integral_trace _ _ _ hp (matIntegral_rightMap hp (integral_power _ _ _ _ hp a) (integral_power _ _ _ _ hp w))

#print axioms integral_power
#print axioms integral_trace
#print axioms integral_mixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
