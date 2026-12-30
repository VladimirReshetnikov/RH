import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalScaling
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.RationalDiagonalDeterminant

/-! # Local tests on individual entries of the projected matrix

At each prime choose a multiplier for each row and column. An
entry needs a lower valuation bound only if it is nonzero. The
total cost is the sum of the valuations of the two lists. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDiagonalDeterminant (diagonalValuation diagonal_determinant_valuation)
open RationalDiagonalMatrix (diagonal nonzeroEntries entryFloors scaled_integral)
open RationalPrimeValuation (value)

variable {Γ : List (Fm PTm 1)} {D : PRAModel} {t : D.V}
  (a : MarkedTest) (q : Request) (r v e M y : PTm 1)

def MarkedTest.entryTest (p S T : PTm 1) :=
  let A := markedProjection q a.witness
  let m := A.columns
  let B := A.projectedTest a.H a.i a.x
  nonzeroEntries S m ⋏ nonzeroEntries T m ⋏ entryFloors p S B T m ⋏
    zle (requiredOrder q r v e M p + diagonalValuation p S m + diagonalValuation p T m) (value p y)

theorem MarkedTest.change_of_entries (p S T : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] a.entryTest q r v e M y p S T) :
    let m := (markedProjection q a.witness).columns
    Γ ⊢[PRAAx] a.integralChange q r v e M y p (diagonal S m) (diagonal T m) := by
  intro m
  have l := diagonal_determinant_valuation p S m hp h.andE₁
  have f := diagonal_determinant_valuation p T m hp h.andE₂.andE₁
  refine .andI l.andE₁ (.andI f.andE₁ (.andI (scaled_integral hp h.andE₂.andE₂.andE₁) ?_))
  ipra_zle zsl h.andE₂.andE₂.andE₂ with -ZT.toZ_eq l.andE₂ - ZT.toZ_eq f.andE₂

theorem MarkedTest.changes_of_entries
    (h : ∀ p, prime p ∈ theory D t →
      comparisonPrime q r v e M (multiply (a.det q) y) p ∈ theory D t →
        ∃ (b : MarkedTest) (S T : PTm 1),
          b.comparison a q (theory D t) ∧ b.entryTest q r v e M y p S T ∈ theory D t) :
    a.primeChanges q r v e M y (theory D t) := by
  intro p hp key
  obtain ⟨b,S,T,cmp,cert⟩ := h p hp key
  let m := (markedProjection q b.witness).columns
  refine ⟨b,diagonal S m,diagonal T m,cmp,?_⟩
  ipra_derive [hp,cert]
  exact b.change_of_entries q r v e M y p S T hp cert

#print axioms MarkedTest.change_of_entries
#print axioms MarkedTest.changes_of_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
