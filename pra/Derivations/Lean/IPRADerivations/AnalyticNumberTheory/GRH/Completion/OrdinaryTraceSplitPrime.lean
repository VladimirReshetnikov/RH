import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSelected

/-! # A split prime and an evaluation row for the actual ordinary order

The cutoff F is arbitrary. The prime depends only on x and F,
so the precision can be fixed later, using the prime itself.
The order is exactly the table used in the ordinary trace diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra


open LeanProofs.IPRA.Analysis.RationalSplitColumn (unitBasisEigenrow)
open Primes (prime)
open SpreadNeighborTraceReduction (level level_at level_guards)
open SpreadNeighborSplitChart (choose prime_at_level)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitPrime (x F : PTm n) := choose (inst1 (level (var 0)) x) F

theorem split_at_level (x F k : PTm n) :
    let A := levelTables x
    let p := splitPrime x F
    ∃ L, Γ ⊢[PRAAx] prime p ⋏ lt F p ⋏ unitBasisEigenrow p k A.E A.a A.dim L := by
  have h := prime_at_level (Γ := Γ) (var 0) x F
  have guard := (level_guards (Γ := Γ) (var 0) x).andE₁
  have eq : Γ ⊢[PRAAx] SpreadNeighborOrdinaryConductor.conductor (succ (binaryIndex x))
      (ternaryIndex x) ≐ inst1 (level (var 0)) x := by
    rw [level_at]
    exact level_conductor x
  obtain ⟨L,row⟩ := tables_at_precision _ _ k h.andE₁ guard eq h.andE₂.andE₁
  exact ⟨L,.andI h.andE₁ (.andI h.andE₂.andE₂ row)⟩

#print axioms split_at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
