import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisDeterminantTwist
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct

/-! # Independence of the columns of a twisted test

The occupied cell supplies independent selected columns. The filling
action is injective, and the determinant weight is nonzero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalActionScale (full_scale)
open RationalDeterminantFamily (regular weight_nonzero)
open RationalFillingAction (independent action_full)
open RationalFullRankSolver (fullColumns full_columns_mul)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalReferenceGram (count full_of_cell)
open TerminalSourceFamilyTable (familyAt tableSize columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem twisted_test_full (S q c C T m N : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    let D := cellDiagram S q c
    let d := columns S
    (Γ ⊢[PRAAx] independent D C d) →
    (Γ ⊢[PRAAx] regular T m N) →
    (Γ ⊢[PRAAx] fullColumns (twistedTest D d C T m N) (retainedFillingCount D d) (count D d)) := by
  intro D d rank reg
  have ha := action_full D C d (occupied_valid S q c hc ht) rank
  exact full_columns_mul (full_scale (weight_nonzero reg) ha) (full_of_cell S q c hc ht).andE₂.andE₂

#print axioms twisted_test_full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
