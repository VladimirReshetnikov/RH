import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSplitGenerator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiRowInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSplitSolution
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSplitTable

/-! # Jacobi equations on a trace order with a split generator

The generator supplies the row program. Evaluating it on the units
constructs the tests, and the normalizing column yields both the
nonvanishing row and a left inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Totient (phi)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect primeSolution)
open RationalMatrixAlgebra
open RationalMatrixValuation (eqAt)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder (RowGenerator SplitGenerator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M j v B r : PTm n}
variable {A : TraceOrder n} {G : RowGenerator n}

theorem generator_solution (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (hm : Γ ⊢[PRAAx] le two M)
    (dim : Γ ⊢[PRAAx] le A.dim (phi M)) (field : Γ ⊢[PRAAx] A.field)
    (gen : SplitGenerator Γ q M A G) (unit : Γ ⊢[PRAAx] gcd v M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (next : Γ ⊢[PRAAx] neg (dvd M (succ j)))
    (ib : Γ ⊢[PRAAx] integerRect B A.dim r) :
    let X := primeSolution q (companionMatrix q j v G.T A.dim) B A.dim A.dim r
    let H := splitTable G.F q h M A.dim G.z
    Γ ⊢[PRAAx] matEq (matMul (jacobiMatrix q j v G.T A.dim) X A.dim A.dim r) B A.dim r ⋏
      Fm.iff (integerRect X A.dim r) (imageTest q h M j v H B A.dim r) := by
  have table := splitTable_spec hq hh level gen.rows
  have live := normalized_live hq hm gen.column table.andE₂
  have inv := row_inverse hq hh level dim gen.integer gen.column table.andE₁ table.andE₂
  exact split_solution hq hh level hm unit hj next field gen.regular gen.integer gen.period
    table.andE₁ live inv.andE₁ (eqAt hq inv.andE₂) ib

#print axioms generator_solution

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
