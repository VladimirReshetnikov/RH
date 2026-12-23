import IPRADerivations.Core.FixedSumTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetRowTotals
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetSparsePrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalDegree

/-! # Sum charges on the actual packed filling

Only row selections are transported by the permutations. There is no
matching condition on the boxes in two different fillings. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.PermutationIncidence (exchangeFamily subst_exchangeFamily)
open GradeBudget (rowAgreement subst_rowAgreement sparseTable subst_sparseTable)
open MinorBudget
  (total chargeBody subst_localSum site_at rowTotal tailTotal row_part_at tail_part_at usableColumns
   subst_usableColumns coversHeights row_budget sparse_column_prices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def aligned (M U J k Q r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    (rowAgreement (entry (Syn.shift M) (var 0)) (entry (Syn.shift U) (var 0))
      (entry (Syn.shift J) (var 0)) (entry (Syn.shift k) (var 0)) ⋏
      le (entry (Syn.shift k) (var 0)) (Syn.shift r)))

def usable (M V Q N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    usableColumns (entry (Syn.shift M) (var 0)) (Syn.shift N) (entry (Syn.shift V) (var 0))
      (length (entry (Syn.shift V) (var 0))))

ipra_subst aligned [Syn.subst_shift,Syn.shift_subst]
ipra_subst usable [Syn.subst_shift,Syn.shift_subst]

theorem aligned_at {M U J k Q r s : PTm n}
    (sel : Γ ⊢[PRAAx] aligned M U J k Q r) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] rowAgreement (entry M s) (entry U s) (entry J s) (entry k s) ⋏ le (entry k s) r := by
  ipra_elim sel at s with [hs] using [aligned,subst_entry,subst_rowAgreement]

theorem usable_at {M V Q N s : PTm n}
    (ok : Γ ⊢[PRAAx] usable M V Q N) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] usableColumns (entry M s) N (entry V s) (length (entry V s)) := by
  ipra_elim ok at s with [hs] using [usable,subst_entry,subst_length,subst_usableColumns]

theorem covered_at {V K Q N s : PTm n}
    (hist : Γ ⊢[PRAAx] exactCounts V K Q N) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] coversHeights (entry V s) (length (entry V s)) (entry K s) N := by
  have row : Γ ⊢[PRAAx] exactRow (entry V s) (entry K s) N := by
    ipra_elim hist at s with [hs] using [exactCounts,subst_entry,subst_exactRow]
  unfold coversHeights
  ipra_enter [hh] using [subst_length]
  have e := row.allOpen.wk.impE hh
  simp only [Syn.shift,subst_entry] at e
  exact le_congr e.eqSymm (.eqRefl _) (le_refl _)

/-- The rank N is also the height and label bound. The number d of
permutations and the maximum r of the row counts play different roles. -/
theorem charge_sum {M U A B J k Q d r V K N : PTm n} (t : PTm n)
    (perm : Γ ⊢[PRAAx] routes A B Q d) (swap : Γ ⊢[PRAAx] exchangeFamily A M U Q d)
    (hd : Γ ⊢[PRAAx] le one d) (sel : Γ ⊢[PRAAx] aligned M U J k Q r)
    (ok : Γ ⊢[PRAAx] usable M V Q N) (hist : Γ ⊢[PRAAx] exactCounts V K Q N) :
    Γ ⊢[PRAAx] le
      (rowTotal M V J k Q + total chargeBody (fullRecords V t Q N) (sparseTable M A B Q d N) V Q)
      (rowTotal U V J k Q + tailTotal M K r N Q) := by
  unfold rowTotal total tailTotal
  ipra_sum_lin_fixed on Q [hs] with [perm,swap,hd,sel,ok,hist] using [subst_fullRecords,subst_sparseTable,
    subst_routes,subst_exchangeFamily,subst_aligned,subst_usable,subst_exactCounts]
  ipra_rw [row_part_at,row_part_at,site_at,tail_part_at,full_count _ _ _ _ _ hs] using [subst_localSum]
  have pick := aligned_at sel hs
  exact row_budget (sparse_column_prices _ perm swap hd hs pick.andE₁) (usable_at ok hs)
    (covered_at hist hs) pick.andE₂

#print axioms aligned_at
#print axioms usable_at
#print axioms covered_at
#print axioms charge_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
