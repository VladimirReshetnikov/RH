import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLiteralTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortCopies
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianIntegerParts

/-! Every auxiliary class column fits the common dictionary with one
extra unit above the row count raised to the total height. The spare
unit permits the constant packet even when the coefficient cap is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (subst_cell)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal subst_heightTotal)
open SpreadColumnBasis (classColumns subst_coefficients subst_width)
open SpreadColumnBasis.Short (classes_bound parts_bound)
open SpreadNeighborRepeatedColumns (subst_copies)
open TerminalReferenceGram (count subst_count)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_tableSize subst_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem classes_fit (S q l c : PTm n) (hl : Γ ⊢[PRAAx] lt l (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l))) :
    let D := cellDiagram S q l
    let d := columns S
    Γ ⊢[PRAAx] fitsBook (classColumns D d c) (count D d*c) (SpreadColumnBasis.width D d*c)
      (succ (pw q (heightTotal S l))) := by
  dsimp only
  unfold fitsBook fitsRow
  ipra_enter [hi,hj] with [hl,ht] using [classColumns,subst_copies,subst_coefficients,subst_width,
    subst_count,subst_cellDiagram,subst_columns,subst_heightTotal,subst_length,subst_familyAt,
    subst_tableSize,subst_fitsLiteral,subst_cell]
  have h := classes_bound _ _ _ _ _ _ hl ht hi hj
  exact .andI h.andE₁ (le_trans (parts_bound _ _ h.andE₁ h.andE₂) (le_succ_self _))

#print axioms classes_fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
