import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryBlock

/-! Exact division by the split prime follows from ordinary integer descent. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open ComplexLogarithmRemainder (oneCode)
open GaussianIntegerCell (isIntCell)
open GaussianRationalHorner (qmul ofGaussian)
open RationalPrimeDivisibility (qDivisible)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x : PTm n}

theorem exact_division (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] isIntCell x)
    (d : Γ ⊢[PRAAx] qDivisible p one x) :
    Γ ⊢[PRAAx] isIntCell (qmul (ofGaussian oneCode p) x) :=
  GaussianIntegerCell.isIntCell_div_prime hp h d

#print axioms exact_division

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
