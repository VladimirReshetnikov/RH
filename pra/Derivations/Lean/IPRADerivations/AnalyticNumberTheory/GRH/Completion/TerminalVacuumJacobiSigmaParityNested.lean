import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTableSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityPlucker

/-! Exact reading of the nested named rectangle. Both finite families query all cells at one common, explicitly computed precision. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityNested

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFastValueCut (exponent)
open GaussianNamedFiniteSumFamily (body data finite)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (columnFirst columnBody columnSumBody)
open TerminalVacuumJacobiSigmaParityBlock (blockF)
open TerminalVacuumJacobiSigmaParityTable (table params sliceF)
open TerminalVacuumJacobiSigmaParityRectangle (outer outer_at rectangleF rectangle)
open TerminalVacuumJacobiSigmaParityTableRow (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev clock (N K j : PTm n) := GaussianNamedRectangle.clock N K j
ipra_subst clock [GaussianNamedRectangle.subst_clock]

theorem after (N K j : PTm n) : Γ ⊢[PRAAx] le j (clock N K j) :=
  GaussianNamedRectangle.after N K j

theorem column (N u j x : PTm n) :
    Γ ⊢[PRAAx] sum (columnBody matrix) N (pairT u (pairT j x)) ≐
      finite blockF table j N (pairT u x) :=
  GaussianNamedRectangle.column blockF table N u j x

theorem read (N u j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnSumBody matrix) u (pairT N (pairT (exponent N j) x)) ≐
      inst2 (body sliceF outer) u (pairT j (pairT N x)) :=
  GaussianNamedRectangle.read blockF table N u j x

theorem nested (N K j x : PTm n) :
    Γ ⊢[PRAAx] columnFirst matrix N K (pairT (clock N K j) x) ≐
      ap2 rectangleF j (data K (pairT N x)) :=
  GaussianNamedRectangle.nested blockF table N K j x

#print axioms after
#print axioms column
#print axioms read
#print axioms nested

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityNested
