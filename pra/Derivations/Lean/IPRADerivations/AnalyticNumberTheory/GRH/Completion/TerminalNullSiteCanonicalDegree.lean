import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetStageDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalSetup
import IPRADerivations.Foundations.SequenceEntries

/-! # The stacked degree from exact counts on the input selectors

A comparison of decoded entries suffices. Equality of whole
sequence codes is unnecessary. The number of rows of the
canonical records can differ from the initial stage rank. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length subst_length packed_vectors_eq_of_entries sequence_ext)
open LeanProofs.IPRA.Foundations.Table (cell table_row)
open MinorBudget (counts countEntry counts_at multiplicity subst_multiplicity subst_counts)
open MinorSource (records)
open GradeBudget (boxMass weighted subst_sums subst_unitRows height_at degree_counts stage_mass)
open TerminalNullChoice.Stage (table table_at level baseShift boxOffset subst_table subst_level)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exactRow (V K N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    multiplicity (Syn.shift V) (length (Syn.shift V)) (var 0) ≐ entry (Syn.shift K) (var 0))

def exactCounts (V K Q N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    exactRow (entry (Syn.shift V) (var 0)) (entry (Syn.shift K) (var 0)) (Syn.shift N))

ipra_subst exactRow [Syn.subst_shift,Syn.shift_subst,subst_multiplicity,subst_length,subst_entry]
ipra_subst exactCounts [Syn.subst_shift,Syn.shift_subst,subst_exactRow,subst_entry]

private theorem exact_row_at (V K Q N s : PTm n) (hist : Γ ⊢[PRAAx] exactCounts V K Q N)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] exactRow (entry V s) (entry K s) N := by
  ipra_elim hist at s with [hs] using [exactCounts,subst_exactRow,subst_entry]

private theorem exact_height_at (V K N h : PTm n) (row : Γ ⊢[PRAAx] exactRow V K N)
    (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] multiplicity V (length V) h ≐ entry K h := by
  ipra_elim row at h with [hh] using [exactRow,subst_multiplicity,subst_length,subst_entry]

theorem full_counts_at (V t Q b N s h : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] cell (counts (fullRecords V t Q b) V Q N) s h ≐
      multiplicity (entry V s) (length (entry V s)) h := by
  refine (counts_at _ _ _ _ _ _ hs hh).eqTrans ?_
  ipra_rw [full_count V t Q b s hs] using [subst_multiplicity]

theorem full_mass (V K t Q b N : PTm n) (hist : Γ ⊢[PRAAx] exactCounts V K Q N) :
    Γ ⊢[PRAAx] boxMass (counts (fullRecords V t Q b) V Q N) Q N ≐ boxMass K Q N := by
  unfold boxMass weighted
  apply sum_congr_bounded
  ipra_enter [hs] with [hist] using [subst_sums,subst_unitRows,subst_counts,subst_fullRecords,subst_exactCounts]
  have row := exact_row_at _ _ _ _ _ hist hs
  ipra_rw [oB_at,oB_at]
  apply sum_congr_bounded
  ipra_enter [hh] with [hs,row] using
    [subst_sums,subst_unitRows,subst_counts,subst_fullRecords,subst_exactRow,subst_entry]
  ipra_rw [height_at,height_at]
  exact congrMul (.eqRefl _) ((full_counts_at _ _ _ _ _ _ _ hs hh).eqTrans (exact_height_at _ _ _ _ row hh))

/-- Both tables are actual sequences of actual rows of the given
length. Thus these observations also give equality of the codes. -/
theorem stage_counts_code (A W m h j g V t Q b : PTm n)
    (hist : Γ ⊢[PRAAx] exactCounts V (table A W m h j g Q) Q (level m h j)) :
    Γ ⊢[PRAAx] counts (fullRecords V t Q b) V Q (level m h j) ≐ table A W m h j g Q := by
  refine packed_vectors_eq_of_entries Q _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hs] with [hist] using [subst_counts,subst_fullRecords,subst_level,subst_table,subst_exactCounts]
  have row := exact_row_at _ _ _ _ _ hist hs
  refine sequence_ext _ _ _ _ _ _ _ (table_row countEntry _ _ _ _ hs)
    (table_at _ _ _ _ _ _ _ _ hs) ?_
  ipra_enter [hh] with [hs,row] using
    [subst_counts,subst_fullRecords,subst_level,subst_table,subst_entry,subst_exactRow]
  exact (full_counts_at _ _ _ _ _ _ _ hs hh).eqTrans (exact_height_at _ _ _ _ row hh)

theorem full_stage_degree (A W m h j g V G C t Q b : PTm n)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (hb : Γ ⊢[PRAAx] le b (level m h j))
    (ok : Γ ⊢[PRAAx] tableBounds V t Q b)
    (hist : Γ ⊢[PRAAx] exactCounts V (table A W m h j g Q) Q (level m h j)) :
    let D := fullRecords V t Q b
    Γ ⊢[PRAAx] MinorSource.degree (records D (fullLabels t Q) V G C t Q b) D Q ≐
      boxTotal A W m (boxOffset m h j g) Q :=
  (degree_counts _ _ _ _ _ _ _ _ _ hb (full_setup V t Q b G C ok)).eqTrans
    ((full_mass _ _ _ _ _ _ hist).eqTrans (stage_mass _ _ _ _ _ _ _ hm hh room))

#print axioms full_counts_at
#print axioms full_mass
#print axioms stage_counts_code
#print axioms full_stage_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
