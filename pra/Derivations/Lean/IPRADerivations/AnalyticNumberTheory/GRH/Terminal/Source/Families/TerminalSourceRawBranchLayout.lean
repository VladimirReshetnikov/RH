import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawFibreCoverage
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRemovedRow
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceRowProjection

/-!
# Layout of a raw-order marking at an open computed branch

The source table provides distinct global rows and locates the restored
row. The raw-order marking supplies the same rows through the original
fibre map. The original diagram supplies the label pairing and matches
the actual profile heights.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawBranchLayout

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ subst_succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (entriesEqual subst_entriesEqual entries_at
  distinct distinctFrom subst_distinct distinct_at)
open TerminalBorderingColumns (columnCount heightAt input_column_count input_height_at subst_columnCount subst_heightAt)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix)
open TerminalDiagramRadix (marked_column_height)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalFillingMarkedPairedRows (markedSourceRows subst_markedSourceRows originalSourcePairs
  subst_originalSourcePairs marked_source_paired_prefix)
open TerminalFillingProductAction (height subst_height fillingValid subst_fillingValid)
open TerminalFillingSourceRowProjection (factorLayout sourceRowLayout)
open TerminalInterlacingWords (interlacingWords subst_interlacingWords)
open TerminalSourceFamilyTable (tableSize profile columns horizon columnColours rowColours
  familyAt familyTable restoreRows childTable subst_tableSize subst_profile subst_familyTable subst_restoreRows subst_childTable)
open TerminalSourceHeightWords (decodedHeights)
open TerminalSourceFamilyBranchLookup (memberBranch subst_memberBranch)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_familyAt)
open TerminalSourceFamilyRowOrder (table_rows_distinct_at)
open TerminalSourceFamilyRemovedRow (family_at_succ_removed_row removed_row_of_equal_entries)
open TerminalSourceRawFibreMarking (rawFibreMarking subst_rawFibreMarking)
open TerminalSourceRawFibreCoverage (rawFibreCoverage subst_rawFibreCoverage raw_fibre_marking_valid
  raw_fibre_marked_entries_equal)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each original diagram column has the indicated source label pairs
and the height read from the actual table profile. -/
def tableDiagramShape (D U p : PTm n) : Fm PTm n :=
  .all (lt (var 0) (columnCount (Syn.shift p)) ⟶
    (originalSourcePairs (Syn.shift D) (Syn.shift U) (var 0) ⋏
      (height (entry (Syn.shift D) (var 0)) ≐ heightAt (Syn.shift p) (var 0))))

ipra_subst tableDiagramShape [subst_up_shift', subst_lt, subst_columnCount, subst_originalSourcePairs,
  subst_height, subst_entry, subst_heightAt]

theorem table_diagram_shape_at (D U p j : PTm n) (shape : Γ ⊢[PRAAx] tableDiagramShape D U p)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) :
    Γ ⊢[PRAAx] originalSourcePairs D U j ⋏ (height (entry D j) ≐ heightAt p j) := by
  unfold tableDiagramShape at shape
  exact .impE (by
    ipra_simpa_inst [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_columnCount,
      subst_originalSourcePairs, subst_height, subst_entry, subst_heightAt] using shape.allE j) hj

private theorem distinct_of_matching_entries (R Q h : PTm n)
    (same : Γ ⊢[PRAAx] entriesEqual R Q h) (raw : Γ ⊢[PRAAx] distinct Q h) :
    Γ ⊢[PRAAx] distinct R h := by
  have same' := same.shift.shift; have raw' := raw.shift.shift
  unfold distinct distinctFrom
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift] at same' raw' ⊢
  exact .impI (.impE (distinct_at _ _ (var 1) (var 0) raw'.wk.wk Prf.hyp1 Prf.hyp0).wk
    ((entries_at _ _ _ (var 1) same'.wk.wk Prf.hyp1).wk.eqSymm.eqTrans
      (Prf.hyp0.eqTrans (entries_at _ _ _ (var 0) same'.wk.wk (lt_of_lt_of_le Prf.hyp0 (le_of_lt Prf.hyp1))).wk)))

/-- The exact interlacing word of the branch returned for a live
successor-family index. -/
def rawBranchWord (S r c i : PTm n) : PTm n :=
  let p := profile S r c
  entry (interlacingWords p) (memberBranch p (restoreRows S r) (childTable (familyTable S r) p) i)

ipra_subst rawBranchWord [subst_profile, subst_entry, subst_interlacingWords, subst_memberBranch, subst_restoreRows,
  subst_childTable, subst_familyTable]

private theorem raw_branch_factor_layout (D U S r c i j : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S (succ r) c)))
    (hj : Γ ⊢[PRAAx] lt j (columnCount (profile S r c)))
    (valid : Γ ⊢[PRAAx] fillingValid D (columnCount (profile S r c)))
    (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (coverage : Γ ⊢[PRAAx] rawFibreCoverage D U (familyAt S (succ r) c) (columnCount (profile S r c))) :
    let p := profile S r c
    let d := columnCount p
    let F := familyAt S (succ r) c
    let P := rawFibreMarking D U F d
    Γ ⊢[PRAAx] factorLayout (entry (diagramPolynomials D P d (length F)) i) (markedSourceRows D P U d i)
      p (rawBranchWord S r c i) r j := by
  intro p d F P
  let Q := entry (entry F i) j
  let R := entry (markedSourceRows D P U d i) j
  let E := fstT (entry (entry (diagramPolynomials D P d (length F)) i) j)
  let H := heightAt p j
  let h := height (entry D j)
  have hs := table_diagram_shape_at D U p j shape hj
  have align : Γ ⊢[PRAAx] h ≐ H := hs.andE₂
  have hTable : Γ ⊢[PRAAx] H ≐ tableRowHeight S c j :=
    input_height_at _ _ _ _ _ _
  have sourceJ : Γ ⊢[PRAAx] lt j (columns S) := lt_congr (.eqRefl _) (input_column_count _ _ _ _ _) hj
  have validMarking := raw_fibre_marking_valid D U F d coverage
  have paired : Γ ⊢[PRAAx] pairedPrefix E R h :=
    marked_source_paired_prefix D P U d (length F) i j hi hj valid validMarking hs.andE₁
  have eqs : Γ ⊢[PRAAx] entriesEqual R Q h := raw_fibre_marked_entries_equal D U F d i j coverage hi hj
  let A : Fm PTm (n+1) := pairedPrefix (Syn.shift E) (Syn.shift R) (var 0) ⋏
    entriesEqual (Syn.shift R) (Syn.shift Q) (var 0)
  have atDiagram : Γ ⊢[PRAAx] A.subst (Syn.inst h) := by
    ipra_simpa_inst [A, Fm.subst_and, subst_pairedPrefix, subst_entriesEqual] using paired.andI eqs
  have same : Γ ⊢[PRAAx] pairedPrefix E R H ⋏ entriesEqual R Q H := by
    ipra_simpa_inst [A, Fm.subst_and, subst_pairedPrefix, subst_entriesEqual] using Prf.eqSubst1 A align atDiagram
  have allDistinct := table_rows_distinct_at S (succ r) c i j hc hi sourceJ
  let B : Fm PTm (n+1) := distinct (Syn.shift Q) (var 0)
  have atRaw : Γ ⊢[PRAAx] B.subst (Syn.inst (tableRowHeight S c j)) := by
    ipra_simpa_inst [B, subst_distinct] using allDistinct
  have raw : Γ ⊢[PRAAx] distinct Q H := by
    ipra_simpa_inst [B, subst_distinct] using Prf.eqSubst1 B hTable.eqSymm atRaw
  have membership := removed_row_of_equal_entries R Q p (rawBranchWord S r c i) j r same.andE₂
    (family_at_succ_removed_row S r c i j hc hi sourceJ)
  exact ((marked_column_height D P d (length F) i j hi hj).eqTrans align).andI
    (same.andE₁.andI ((distinct_of_matching_entries R Q H same.andE₂ raw).andI membership))

/-- Uniform layout for the exact open-index marking and its PR
interlacing branch under the original diagram's shape and fibre
coverage certificates. -/
theorem raw_branch_layout (D U S r c i : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S (succ r) c)))
    (valid : Γ ⊢[PRAAx] fillingValid D (columnCount (profile S r c)))
    (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (coverage : Γ ⊢[PRAAx] rawFibreCoverage D U (familyAt S (succ r) c) (columnCount (profile S r c))) :
    let p := profile S r c
    let d := columnCount p
    let F := familyAt S (succ r) c
    let P := rawFibreMarking D U F d
    Γ ⊢[PRAAx] sourceRowLayout (entry (diagramPolynomials D P d (length F)) i) (markedSourceRows D P U d i)
      p (rawBranchWord S r c i) r := by
  intro p d F P
  have hc' := hc.shift; have hi' := hi.shift; have valid' := valid.shift
  have shape' := shape.shift; have coverage' := coverage.shift
  unfold sourceRowLayout
  refine .allI (.impI ?_)
  simp [Fm.shift, Syn.shift, subst_familyAt, p, d, F, P] at hc' hi' valid' shape' coverage' ⊢
  exact raw_branch_factor_layout _ _ _ _ _ _ (var 0) hc'.wk hi'.wk Prf.hyp0 valid'.wk shape'.wk coverage'.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawBranchLayout
