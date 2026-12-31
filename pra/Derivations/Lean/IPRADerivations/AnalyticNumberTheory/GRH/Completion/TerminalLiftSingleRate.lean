import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftQuoted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSingleJet

/-! # The single jet at the quoted rates

The quote already gives a positive denominator at every stage.
Estimate the matrix on its actual incoming vector using the same
rate at every tuple of classes. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open TerminalGramProducer (ratio)
open TerminalLiftProduct (gain)
open TerminalLiftResidual (norm)
open TerminalLiftTuple (count)

variable (s : Program) (r : ZB)

theorem quoted_gain {n : ℕ} {Γ : List (Fm PTm n)} (j a J y : PTm n) :
    Γ ⊢[PRAAx] gain (s.withRates r).num (s.withRates r).den j (pairT a (pairT J y)) ≐
      ratio (quoteNum r j J y) (quoteDen r j J y) := by
  unfold gain
  ipra_rw [s.numerator_at r j a J y,s.denominator_at r j a J y] using [ratio]

theorem quoted_single_all_tuples {M : PRAModel} {z : M.V} {I D J m : PTm 1}
    (a y : PTm 1) (gen : Generated M z) (hD : le one D ∈ theory M z)
    (hJ : le one J ∈ theory M z) :
    let x := pairT a (pairT J y)
    le one (count s.radix x m) ∈ theory M z →
    (∀ p, lt p (count s.radix x m) ∈ theory M z →
      rationalLE (norm (s.start x p) (s.width x zero) zero) (ratio I D) ∈ theory M z) →
    (∀ p, lt p (count s.radix x m) ∈ theory M z → ∀ j, lt j m ∈ theory M z →
      rationalLE (norm (s.applyAt s.jet x p j (s.value x p j)) (s.width x (succ j)) zero)
        (multiply (ratio (quoteNum r j J y) (quoteDen r j J y))
          (norm (s.value x p j) (s.width x j) zero)) ∈ theory M z) →
    (s.singleJet.withRates r).allTuples I D x m ∈ theory M z := by
  intro x hc init steps
  refine (s.withRates r).single_all_tuples gen hD hc ?_ init ?_
  · intro j _
    ipra_derive [hJ]
    exact (s.quoted r j a J y hJ).andE₁.andE₂
  · intro p hp j hj
    ipra_derive [step := steps p hp j hj]
    exact rationalLE_congr (.eqRefl _)
      (multiply_congr (s.quoted_gain r j a J y).eqSymm (.eqRefl _)) step

#print axioms quoted_gain
#print axioms quoted_single_all_tuples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
