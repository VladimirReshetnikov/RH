import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisSelector

/-! The source validity predicate already supplies the initial right selectors.
An alignment need only present the dimensions, heights and label matrix at each site. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open TerminalFillingProductAction (dimension height subst_dimension subst_height fillingValid
  subst_fillingValid valid_at selection_transport sameColumnShape subst_sameColumnShape)
open TerminalFillingMinorAction (selectionIn selection_in_at)
open TerminalFillingMarkedPairedRows (initialColumns subst_initialColumns)
open TerminalFillingDiagramRows (same_shape_at)
open MinorSubst (fitsSource subst_fitsSource shape_at subst_shape)
open TerminalSourceRawBranchLayout (tableDiagramShape subst_tableDiagramShape table_diagram_shape_at)
open TerminalSourceFamilyTable (profile subst_profile)
open TerminalBorderingColumns (columnCount subst_columnCount)
open TerminalFillingMarkedPairedRows (originalSourcePairs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def alignedColumn (D E m S V j : PTm n) :=
  let c := entry D j
  dimension c ≐ m ⋏ height c ≐ sndT (entry V j) ⋏ scalarFields (fstT c) 0 ≐ entry E (entry S j)
ipra_subst alignedColumn

def aligned (D E m S V r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ alignedColumn (Syn.shift D) (Syn.shift E) (Syn.shift m)
    (Syn.shift S) (Syn.shift V) (var 0))
ipra_subst aligned [Syn.subst_shift,Syn.shift_subst]

theorem aligned_at (D E m S V r j : PTm n) (ha : Γ ⊢[PRAAx] aligned D E m S V r)
    (hj : Γ ⊢[PRAAx] lt j r) : Γ ⊢[PRAAx] alignedColumn D E m S V j := by
  ipra_elim ha at j with [hj] using [aligned,subst_alignedColumn]

theorem matched_profile (D E m S V U p : PTm n)
    (ha : Γ ⊢[PRAAx] aligned D E m S V (columnCount p))
    (hp : Γ ⊢[PRAAx] tableDiagramShape D U p) :
    Γ ⊢[PRAAx] matchesDiagram D E m S V (columnCount p) := by
  unfold matchesDiagram
  ipra_enter [hj] with [ha,hp] using [subst_aligned,subst_tableDiagramShape,subst_columnCount]
  have c := aligned_at _ _ _ _ _ _ _ ha hj
  have e := (table_diagram_shape_at _ _ _ _ hp hj).andE₁
  exact .andI c.andE₁ (.andI c.andE₂.andE₁ (.andI c.andE₂.andE₂ e.andE₂))

theorem source_match (a : Family n) (E m S V : PTm n)
    (ha : Γ ⊢[PRAAx] aligned a.diagram E m S V a.count) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] matchesDiagram a.diagram E m S V a.count :=
  matched_profile _ _ _ _ _ a.fibres (profile a.shape a.rows a.level) ha ok.andE₂.andE₂.andE₁

#print axioms aligned_at
#print axioms matched_profile
#print axioms source_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
