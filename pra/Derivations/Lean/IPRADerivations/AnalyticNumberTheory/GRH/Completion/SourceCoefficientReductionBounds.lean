import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMarkingBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawFibreMarking
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableBounds

/-!
# Code bounds for the witnesses of the marking search, with open inputs

The marking search and the inner certificate search scan codes below
bounds computed from the diagram. The standard-model bounds for numerals
are in `TerminalFillingMarkingBounds` and `TerminalSignedTableReading`.

For arbitrary terms, `raw_marking_code_bound` proves that the raw marking
of a family fits below `markingCodeBound D d` given the family size bound
`markingCountBound D d`. It uses the general sequence bound from
`Foundations.SequenceCaps`. This module also re-exports the signed table
bound from `Analysis.TableBounds` for the inverse and expansion witnesses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionBounds

open_ipra
open LeanProofs.IPRA.Foundations.LeastBoundedWitness (mu_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalDiagramRadix (first_projection_le second_projection_le entry_le_code)
open TerminalFillingMarkingBounds (markingCountBound markingCodeBound)
open TerminalFillingProductAction (dimension height)
open TerminalSourceRawFibreMarking
  (fibreColumnMarking fibre_column_marking_at rawWordMarking raw_word_marking_at rawFibreMarking
    raw_fibre_marking_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Foundations.SequenceCaps
  (constant_stack_le_add constant_sequence_le sequence_le_cap)
export LeanProofs.IPRA.Analysis.TableBounds (row_le_cap table_lt_signed_bound)

/-- The selector word of one column is bounded by the constant word of the diagram code, when the
column's height and dimension are at most that code. -/
theorem fibre_column_marking_le (U R b h D : PTm n) (hb : Γ ⊢[PRAAx] le b D) (hh : Γ ⊢[PRAAx] le h D) :
    Γ ⊢[PRAAx] le (fibreColumnMarking U R b h) (sequence (var 1) D D) := by
  refine sequence_le_cap _ h (pairT U (pairT b R)) D D hh ?_
  simpa [fibreColumnMarking, Syn.shift] using
    le_congr (fibre_column_marking_at (Syn.shift U) (Syn.shift R) (Syn.shift b) (Syn.shift h) (var 0) Prf.hyp0).eqSymm
      (.eqRefl _) (le_trans (mu_le _ _) (Order.shift_le hb).wk)

/-- The marking of one emitted word is bounded by the constant filling code of the diagram. -/
theorem raw_word_marking_le (D U R d : PTm n) :
    Γ ⊢[PRAAx] le (rawWordMarking D U R d) (sequence (var 1) d (sequence (var 1) D D)) := by
  refine sequence_le_cap _ d (pairT D (pairT U R)) d _ (le_refl d) ?_
  simpa [rawWordMarking, Syn.shift] using
    le_congr (raw_word_marking_at (Syn.shift D) (Syn.shift U) (Syn.shift R) (Syn.shift d) (var 0) Prf.hyp0).eqSymm
      (.eqRefl _) (fibre_column_marking_le (Γ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift)
        (entry (Syn.shift U) (var 0)) (entry (Syn.shift R) (var 0))
        (dimension (entry (Syn.shift D) (var 0))) (height (entry (Syn.shift D) (var 0))) (Syn.shift D)
        (le_trans (first_projection_le _) (le_trans (second_projection_le _) (entry_le_code _ _)))
        (le_trans (second_projection_le _) (le_trans (second_projection_le _) (entry_le_code _ _))))

/-- The raw-order marking of a family is below the code bound of the original marking search,
provided the family has at most `markingCountBound D d` members. -/
theorem raw_marking_code_bound (D U F d : PTm n)
    (hcount : Γ ⊢[PRAAx] le (length F) (markingCountBound D d)) :
    Γ ⊢[PRAAx] lt (rawFibreMarking D U F d) (markingCodeBound D d) := by
  refine Order.lt_succ_of_le (sequence_le_cap _ (length F) (pairT D (pairT U (pairT F d)))
    (markingCountBound D d) (sequence (var 1) d (sequence (var 1) D D)) hcount ?_)
  have hi : lt (var 0) (Syn.shift (length F)) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (length (Syn.shift F)) := by
    simpa [Syn.shift] using (Prf.hyp0 : lt (var 0) (Syn.shift (length F)) :: Γ.map Fm.shift ⊢[PRAAx] _)
  simpa [rawFibreMarking, Syn.shift] using
    le_congr (raw_fibre_marking_at (Syn.shift D) (Syn.shift U) (Syn.shift F) (Syn.shift d) (var 0) hi).eqSymm
      (.eqRefl _) (raw_word_marking_le (Γ := lt (var 0) (Syn.shift (length F)) :: Γ.map Fm.shift)
        (Syn.shift D) (Syn.shift U) (entry (Syn.shift F) (var 0)) (Syn.shift d))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionBounds
