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
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedDecision (cases_num)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open SourceCoefficientReductionInvariant
  (columnFibreSound subst_columnFibreSound sourceFibreSound sourceInputsValid)
open TerminalFillingProductAction (dimension)
open TerminalRecursiveSourceFamily (value rowColour columnColour)
open TerminalSourceFamilyShapeReading
  (packedShape packedHeight packed_columns packed_row_colours packed_column_colours packed_height_bound)
open TerminalSourceFamilyTable (columns rowColours columnColours)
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
  let x : PTm 1 := var 0
  let Δ : List (Fm PTm 1) := [lt x (Syn.shift d)]
  have width' : Δ ⊢[PRAAx] Syn.shift d ≐ num l := by
    have lift : Δ ⊢[PRAAx] (d ≐ num l).shift := width.shift.wk
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, PTm.subst_num] using lift
  have bound : Δ ⊢[PRAAx] lt x (num l) := lt_congr (.eqRefl _) width' Prf.hyp0
  refine cases_num l (le_of_lt bound) ?_
  intro j hj
  refine .impI ?_
  let Ξ := (x ≐ num j) :: Δ
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · have old : Ξ ⊢[PRAAx] (F.subst (Syn.inst (num j : PTm 0))).shift := (cases ⟨j, hj⟩).shift.wk.wk
    let atNum : Fin 1 → PTm 1 := fun _ => num j
    have liftFormula :
        (F.subst (Syn.inst (num j : PTm 0))).shift = F.subst atNum := by
      simp only [Fm.shift, Fm.subst_subst]
      congr 1
      funext a
      fin_cases a
      change Syn.subst (fun i : Fin 0 => (var i.succ : PTm 1)) (num j : PTm 0) = (num j : PTm 1)
      simp only [PTm.subst_num]
    have compare (a : Fin 1) : Ξ ⊢[PRAAx] atNum a ≐ var a := by
      fin_cases a
      exact Prf.hyp0.eqSymm
    exact Fm.subst_id F ▸ Prf.eqSubst F atNum var compare (liftFormula ▸ old)
  · exact .botE _ (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl _) bound.wk))

private theorem fibre_row_sound (B : CertifiedProfile A) (j : Fin B.shape.columns)
    (a : Fin (A.dimensions (j.cast B.columns_eq))) :
    let S := packedShape B.shape
    let U := sourceFibreRows A
    let x : PTm 0 := num j.val
    let g := entry (entry U x) (num a.val)
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      lt g (num n) ⋏ (entry (rowColours S) g ≐ entry (columnColours S) x) := by
  intro S U x g
  let j' := j.cast B.columns_eq
  let G := A.enumeration (A.fibre j' a).val
  have row : ([] : List (Fm PTm 0)) ⊢[PRAAx] g ≐ num G.val := source_fibre_row_at A j' a
  let L := entry B.shape.rowColours (num G.val)
  let R := entry B.shape.columnColours x
  have same : rowColour B.shape G.val = columnColour B.shape j.val := by
    refine (B.fibre_test j G).2 ?_
    rw [A.enumeration.symm_apply_apply]
    exact (A.fibre j' a).property
  have empty : (fun i => num (Assignment i) : Fin 0 → PTm 0) = var := by
    funext i
    exact i.elim0
  have equal : ([] : List (Fm PTm 0)) ⊢[PRAAx] L ≐ R := by
    let P : BFm 0 := .eq L R
    have holds : naturalTerms.Holds (formula P) Assignment := same
    change ([] : List (Fm PTm 0)) ⊢[PRAAx] formula P
    simpa only [empty, Fm.subst_id] using prove_bounded_at_numerals P Assignment holds
  refine .andI (lt_congr row.eqSymm (.eqRefl _) (num_lt G.isLt)) ?_
  exact (entry_congr (packed_row_colours B.shape) row).eqTrans
    (equal.eqTrans (entry_congr (packed_column_colours B.shape) (.eqRefl x)).eqSymm)

private theorem original_column_fibre_sound (B : CertifiedProfile A) (j : Fin B.shape.columns) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] columnFibreSound (sourceDiagramCode A) (sourceFibreRows A)
      (packedShape B.shape) (num n) (num j.val) := by
  unfold columnFibreSound
  let S := packedShape B.shape
  let D := sourceDiagramCode A
  let U := sourceFibreRows A
  let x : PTm 0 := num j.val
  let F : Fm PTm 1 :=
    lt (entry (Syn.shift (entry U x)) (var 0)) (Syn.shift (num n : PTm 0)) ⋏
      (entry (Syn.shift (rowColours S)) (entry (Syn.shift (entry U x)) (var 0)) ≐
        Syn.shift (entry (columnColours S) x))
  refine closed_bounded_all (dimension (entry D x)) (A.dimensions (j.cast B.columns_eq)) F
    (coded_dimension_at A (j.cast B.columns_eq)) ?_
  intro a
  ipra_simpa_inst [F, Fm.subst_and, Fm.subst_eq, subst_lt, subst_entry] using fibre_row_sound B j a

/-- The fibre table of the original diagram lists only rows of the matching colour. -/
theorem original_source_fibre_sound (B : CertifiedProfile A) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] sourceFibreSound (sourceDiagramCode A) (sourceFibreRows A)
      (packedShape B.shape) (num n) := by
  unfold sourceFibreSound
  let S := packedShape B.shape
  let D := sourceDiagramCode A
  let U := sourceFibreRows A
  let F : Fm PTm 1 := columnFibreSound (Syn.shift D) (Syn.shift U) (Syn.shift S) (Syn.shift (num n : PTm 0)) (var 0)
  refine closed_bounded_all (columns S) B.shape.columns F (packed_columns B.shape) ?_
  intro j
  ipra_simpa_inst [F, subst_columnFibreSound] using original_column_fibre_sound B j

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
