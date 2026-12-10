import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionInvariant
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceOriginalFibreCoverage

/-!
# The original source inputs satisfy the validity predicate

For every externally fixed prefix diagram `A` with a certified profile `B`, the coded diagram, its
fibre table, the packed shape and the packed height ordinal satisfy
`SourceCoefficientReductionInvariant.sourceInputsValid`. Four of the five conjuncts are existing
theorems; the fifth, soundness of the fibre table, is proved here from the fibre equivalences of
the diagram.

These are closed derivations indexed by the Lean data `A`, `B`: they show that the predicate holds
for the inputs of the fixed-numeral theorem. They are not uniform statements.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionInputs

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.Foundations.BoundedDecision (cases_num)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open SourceCoefficientReductionInvariant (columnFibreSound sourceFibreSound sourceInputsValid)
open TerminalFillingProductAction (dimension)
open TerminalSourceFamilyShapeReading
  (packedShape packedHeight packed_columns packed_row_colours packed_column_colours packed_height_bound)
open TerminalSourceFamilyTable (columns)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode coded_dimension_at)
open TerminalSourceDiagramComputedRows (CertifiedProfile)
open TerminalSourceDiagramPairedRows (sourceFibreRows source_fibre_row_at)
open TerminalSourceOriginalFibreCoverage
  (original_source_fibre_complete original_table_diagram_shape original_filling_valid_at_table_profile)

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {A : PrefixDiagram Row Colour n m colour colourAt}

private theorem closed_bounded_all (d : PTm 0) (l : ℕ) (F : Fm PTm 1)
    (width : ([] : List (Fm PTm 0)) ⊢[PRAAx] d ≐ num l)
    (cases : ∀ j : Fin l, ([] : List (Fm PTm 0)) ⊢[PRAAx] F.subst (Syn.inst (num j.val))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] .all (lt (var 0) (Syn.shift d) ⟶ F) := by
  refine .allI (.impI ?_)
  have bound : [lt (var 0) (Syn.shift d)] ⊢[PRAAx] lt (var 0) (num l) :=
    lt_congr (.eqRefl _) (by simpa [Fm.shift, Syn.shift] using width.shift.wk) Prf.hyp0
  refine cases_num l (le_of_lt bound) fun j hj => .impI ?_
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · have liftFormula : (F.subst (Syn.inst (num j : PTm 0))).shift = F.subst (fun _ => num j) := by
      simp only [Fm.shift, Fm.subst_subst]
      congr 1; funext a; fin_cases a; simp [Syn.inst_zero]
    exact Fm.subst_id F ▸ Prf.eqSubst F (fun _ => num j) var
      (fun a => by fin_cases a; exact Prf.hyp0.eqSymm) (liftFormula ▸ (cases ⟨j, hj⟩).shift.wk.wk)
  · exact .botE _ (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl _) bound.wk))

/-- The fibre table of the original diagram lists only rows of the matching colour. -/
theorem original_source_fibre_sound (B : CertifiedProfile A) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] sourceFibreSound (sourceDiagramCode A) (sourceFibreRows A)
      (packedShape B.shape) (num n) := by
  unfold sourceFibreSound
  let S := packedShape B.shape
  refine closed_bounded_all (columns S) B.shape.columns _ (packed_columns B.shape) fun j => ?_
  simp [Syn.inst_zero, Syn.subst_inst_shift]
  unfold columnFibreSound
  let j' := j.cast B.columns_eq
  refine closed_bounded_all (dimension (entry (sourceDiagramCode A) (num j.val))) (A.dimensions j') _
    (coded_dimension_at A j') fun a => ?_
  simp [Syn.inst_zero, Syn.subst_inst_shift]
  let G := A.enumeration (A.fibre j' a).val
  have row := source_fibre_row_at A j' a
  have empty : (fun i => num (Assignment i) : Fin 0 → PTm 0) = var := funext fun i => i.elim0
  have equal : ([] : List (Fm PTm 0)) ⊢[PRAAx]
      entry B.shape.rowColours (num G.val) ≐ entry B.shape.columnColours (num j.val) := by
    simpa [empty, formula] using prove_bounded_at_numerals
      (.eq (entry B.shape.rowColours (num G.val)) (entry B.shape.columnColours (num j.val))) Assignment
      ((B.fibre_test j G).2 (by rw [A.enumeration.symm_apply_apply]; exact (A.fibre j' a).property))
  exact .andI (lt_congr row.eqSymm (.eqRefl _) (num_lt G.isLt))
    ((entry_congr (packed_row_colours B.shape) row).eqTrans
      (equal.eqTrans (entry_congr (packed_column_colours B.shape) (.eqRefl _)).eqSymm))

/-- The inputs of the fixed-numeral theorem satisfy the validity predicate, at every profile row
`r` and with the row count of the diagram. -/
theorem original_source_inputs_valid (B : CertifiedProfile A) (r : ℕ) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] sourceInputsValid (sourceDiagramCode A) (sourceFibreRows A)
      (packedShape B.shape) (num r) (packedHeight B.shape B.heights) (num n) :=
  (packed_height_bound B.shape B.heights B.valid.1).andI
    ((original_filling_valid_at_table_profile B r).andI
      ((original_table_diagram_shape B r).andI
        ((original_source_fibre_complete B).andI (original_source_fibre_sound B))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionInputs
