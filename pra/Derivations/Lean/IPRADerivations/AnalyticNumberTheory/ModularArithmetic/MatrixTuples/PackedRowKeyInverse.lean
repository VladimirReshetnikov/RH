import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRowKeys
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesTest

/-! # Inverting the row coordinates of a block intertwiner -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (word_ext)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d r B A z i l : PTm n} {T : PTm 2}

theorem fromKeys_rowKeys (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) (ha : Γ ⊢[PRAAx] lt A (size p (d*r) d))
    (hc : Γ ⊢[PRAAx] blockCommutes p d r B A) :
    Γ ⊢[PRAAx] fromKeys T p d r (rowKeys p d r A) z ≐ A := by
  refine ext_blocks hp hd (fromKeys_lt _ _ _ _ _ hp) ha ?_
  unfold agreeBlocks
  ipra_enter [hl] with [hp,hd,h,hc] using
    [subst_rowChart,subst_blockCommutes,subst_rowBlock,subst_rowKeys,subst_fromKeys]
  exact (fromKeys_at _ hp hd h hl).eqTrans ((congrInst2 _ (rowKeys_at _ hp hl) (.eqRefl _)).eqTrans
    (rowChart_decode hp h (rowBlock_lt _ _ _ _ _ hp) (blockCommutes_at hc hl)))

theorem fromKeys_represents (i : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] representsRow p d B (column p d i l) (rowBlock p d r d (fromKeys T p d r i z) l) := by
  ipra_rw [fromKeys_at _ hp hd h hl] using [subst_representsRow]
  exact rowChart_at h (column_lt _ _ _ hp)

theorem fromKeys_commutes (r i : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) :
    Γ ⊢[PRAAx] blockCommutes p d r B (fromKeys T p d r i z) := by
  unfold blockCommutes
  ipra_enter [hl] with [hp,hd,h] using [subst_rowChart,subst_rowBlock,subst_fromKeys,subst_commutes]
  exact (fromKeys_represents _ hp hd h hl).andE₂.andE₁

theorem rowKeys_fromKeys (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) (hi : Γ ⊢[PRAAx] lt i (pw (pw p d) r)) :
    Γ ⊢[PRAAx] rowKeys p d r (fromKeys T p d r i z) ≐ i := by
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      column (Syn.shift p) (Syn.shift d) (Syn.shift (rowKeys p d r (fromKeys T p d r i z))) (var 0) ≐
      column (Syn.shift p) (Syn.shift d) (Syn.shift i) (var 0)) := by
    ipra_enter [hl] with [hp,hd,h] using [subst_rowChart,subst_column,subst_rowKeys,subst_fromKeys]
    exact (rowKeys_at _ hp hl).eqTrans (fromKeys_represents _ hp hd h hl).andE₂.andE₂
  refine word_ext (pw_one_le hp d) (rowKeys_lt _ _ _ hp) hi ?_
  simp only [Syn.shift,pw,subst_ap2]
  exact e.allOpen.wk.impE .hyp0

#print axioms fromKeys_rowKeys
#print axioms fromKeys_commutes
#print axioms rowKeys_fromKeys

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
