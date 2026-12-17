import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisDeterminantTwist
import IPRADerivations.Analysis.LinearAlgebra.Fillings.FillingCountBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnCap
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ProductPowerBound

/-! # The sixfold degree bound for a twisted basis

If the base dominates the square of the row count, the column bound is
at most its power with exponent six times the combined degree. Each
determinant contributes its matrix size to that degree. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalFullRankSolver (fullColumns)
open RationalFillingAction (independent small product integralInputs)
open RationalIndependentColumns (columnCap)
open RationalMatrixAlgebra
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalSourceFamilyTable (familyAt tableSize columns)
open TerminalReferenceGram (count)
open FibreLabel (byColour)

open GaussianRationalSyntheticBounds (natCode)
open RationalDeterminantFamily (regular boundedEntries paired)
open RationalIndependentColumns (column_cap_nat)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalReferenceGram (fits_of_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ : PTm n}

variable (S q c : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
  (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))

include hc ht

theorem retained_cell_count :
    Γ ⊢[PRAAx] le (retainedFillingCount (cellDiagram S q c) (columns S)) (pw q (heightTotal S c)) := by
  have e := Short.degree S q c hc (fits_of_entry S q c zero hc ht)
  ipra_rw [e.eqSymm]
  exact FillingCountBound.retained_count_le (fibre_dimensions S q c)

/-- The basis and the upper bound work for every prime and every
compatible choice of the two lists of local test matrices. -/
theorem short_twisted_bound (A X m N J U W B : PTm n)
    (hq : Γ ⊢[PRAAx] le (q*q) U) (hJ : Γ ⊢[PRAAx] le J U)
    (hm : Γ ⊢[PRAAx] le m U) (hU : Γ ⊢[PRAAx] le one U)
    (hw : Γ ⊢[PRAAx] le (m*N + heightTotal S c) W)
    (hB : Γ ⊢[PRAAx] le (pw U (num 6*W)) B)
    (C T : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let b := retainedFillingCount D d
    let Y := byColour S A
    let V := twistedBasis S q c A X m N
    let L := twistedTest D d C T m N
    (Γ ⊢[PRAAx] independent D Y d) →
    (Γ ⊢[PRAAx] small D Y d J) →
    (Γ ⊢[PRAAx] regular X m N) →
    (Γ ⊢[PRAAx] boundedEntries X m N J) →
    (Γ ⊢[PRAAx] integralInputs ℓ D (product D C Y d) d) →
    (Γ ⊢[PRAAx] paired ℓ T X m N) →
    (Γ ⊢[PRAAx] fullColumns V k k ⋏ columnCap (metric D d) V k k (natCode B) ⋏
      integralRect ℓ (matMul L V b k k) b k) := by
  intro D d k b Y V L rank bound reg size fibres dets
  have h := short_twisted_basis S q c A X m N J hc ht C T hp rank bound reg size fibres dets
  have cost := ProductPowerBound.weighted_square hq hJ hm hU (retained_cell_count S q c hc ht)
    hw (le_refl _)
  exact .andI h.andE₁ (.andI (column_cap_nat h.andE₂.andE₁ (le_trans cost hB)) h.andE₂.andE₂)

#print axioms retained_cell_count
#print axioms short_twisted_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
