import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedBlocks

/-! # Positivity of the source metric before the lift -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalFullRankSolver (positive_blocks positiveBlocks)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalSourceFamilyTable (columns familyAt tableSize)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S q c s r : PTm n}

theorem positive_sum_metric (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c r) :
    Γ ⊢[PRAAx] symmetric (sumMetric S q c r) s ⋏ positivePivots (sumMetric S q c r) s := by
  have h := short_square S q c hc ht
  let D := cellDiagram S q c
  let d := columns S
  have a : Γ ⊢[PRAAx] symmetric (metric D d) (TerminalReferenceGram.count D d) ⋏
      positivePivots (metric D d) (TerminalReferenceGram.count D d) := .andI h.andE₁ h.andE₂.andE₁
  dsimp only [D,d] at a
  ipra_rw [dim] using [subst_symmetric,subst_positivePivots]
  apply positive_blocks
  unfold positiveBlocks
  ipra_enter [hi] with [a] using [subst_symmetric,subst_positivePivots,subst_entry,subst_metricList,
    subst_metric,TerminalReferenceGram.subst_count,SourceCoefficientReductionCellDiagram.subst_cellDiagram,
    TerminalSourceFamilyTable.subst_columns]
  have eq := metricList_at (cellDiagram (Syn.shift S) (Syn.shift q) (Syn.shift c)) (columns (Syn.shift S)) hi
  simp only [Syn.shift] at eq
  ipra_rw [eq] using [subst_symmetric,subst_positivePivots]
  exact a

#print axioms positive_sum_metric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
