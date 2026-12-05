import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingRowProjection

/-!
# The removed row in the actual compiled source family

For every live emitted filling, decode its branch and child directly.
The shared restored ordinal is absent from unchanged columns and is
the last entry of columns to which the branch adds a box.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRemovedRow

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (entriesEqual subst_entriesEqual entries_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open TerminalBorderingColumns (columnCount heightAt shorterHeight removed shorter_height_balance subst_heightAt subst_shorterHeight)
open TerminalBorderingFillings (borderFilling border_filling_last subst_borderFilling)
open TerminalBorderingRowOrder (border_filling_prefix_below)
open TerminalFillingRowProjection (rowAbsent subst_rowAbsent)
open TerminalInterlacingWords (interlacingWords)
open TerminalSourceFamilyTable (tableSize familyAt familyTable childAddress childAt childTable restoreRows columns
  profile restore_rows_at subst_columns)
open TerminalSourceFamilyTableBounds (child_address_bounded)
open TerminalSourceFamilyBranchLookup (memberBranch memberChild family_at_succ_branch_at)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_tableRowHeight subst_familyAt
  table_rows_below table_rows_below_at table_child_height)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 320000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Transfer the removed-row clauses across exact equality at all live
positions. The shortened slot is live whenever a row was inserted. -/
theorem removed_row_of_equal_entries (R Q p w j u : PTm n)
    (same : Γ ⊢[PRAAx] entriesEqual R Q (heightAt p j))
    (raw : Γ ⊢[PRAAx] (((removed p w j ≐ zero) ⟶ rowAbsent Q (heightAt p j) u) ⋏
      ((removed p w j ≐ one) ⟶ entry Q (shorterHeight p w j) ≐ u))) :
    Γ ⊢[PRAAx] (((removed p w j ≐ zero) ⟶ rowAbsent R (heightAt p j) u) ⋏
      ((removed p w j ≐ one) ⟶ entry R (shorterHeight p w j) ≐ u)) := by
  let H := heightAt p j
  let K := shorterHeight p w j
  refine .andI (.impI ?_) (.impI ?_)
  · have eqs := same.shift
    have abs : ((removed p w j ≐ zero) :: Γ).map Fm.shift ⊢[PRAAx] _ :=
      (Prf.impE raw.andE₁.wk Prf.hyp0).shift
    unfold rowAbsent
    refine .allI (.impI ?_)
    simp [Fm.shift, Syn.shift] at eqs abs ⊢
    unfold rowAbsent at abs
    have gate := abs.allE (var 0)
    simp only [Fm.subst_imp, Fm.subst_eq, subst_neg, subst_lt, subst_entry, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] at gate
    exact .impI (.impE (Prf.impE gate.wk.wk Prf.hyp1)
      ((entries_at _ _ _ (var 0) eqs.wk.wk.wk Prf.hyp1).eqSymm.eqTrans Prf.hyp0))
  · have atLast : (removed p w j ≐ one) :: Γ ⊢[PRAAx] lt K H := by
      have height : (removed p w j ≐ one) :: Γ ⊢[PRAAx] H ≐ succ K :=
        (shorter_height_balance p w j).wk.eqSymm.eqTrans ((congrAdd (.eqRefl K) Prf.hyp0).eqTrans
          ((add_succ K zero).eqTrans (congrSucc (add_zero K))))
      exact lt_congr (.eqRefl _) height.eqSymm (Order.lt_succ_of_le (le_refl _))
    exact (entries_at R Q H K same.wk atLast).eqTrans (.impE raw.andE₂.wk Prf.hyp0)

/-- The actual branch gives the fixed shared row's membership in every
column of a live successor-family word, uniformly in the table inputs. -/
theorem family_at_succ_removed_row (S r c t j : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    let p := profile S r c
    let T := familyTable S r
    let X := restoreRows S r
    let b := memberBranch p X (childTable T p) t
    let w := entry (interlacingWords p) b
    let R := entry (entry (familyAt S (succ r) c) t) j
    Γ ⊢[PRAAx] (((removed p w j ≐ zero) ⟶ rowAbsent R (heightAt p j) r) ⋏
      ((removed p w j ≐ one) ⟶ entry R (shorterHeight p w j) ≐ r)) := by
  intro p T X b w R
  let i := memberChild p X (childTable T p) t
  let d := childAddress p w
  let W := entry (familyAt S r d) i
  let k := shorterHeight p w j
  let H := heightAt p j
  let U := entry (borderFilling p w X W) j
  have read := family_at_succ_branch_at S r c t hc ht
  have col : Γ ⊢[PRAAx] R ≐ U := entry_congr read.andE₂.andE₂ (.eqRefl j)
  have jp : Γ ⊢[PRAAx] lt j (columnCount p) :=
    lt_congr (.eqRefl _) (TerminalBorderingColumns.input_column_count _ _ _ _ _).eqSymm hj
  have restored : Γ ⊢[PRAAx] entry X j ≐ r := restore_rows_at S r j hj
  have cw : Γ ⊢[PRAAx] lt i (length (familyAt S r d)) := read.andE₂.andE₁
  have h := table_child_height S r c w j hj
  have cb : Γ ⊢[PRAAx] lt d (tableSize S) := child_address_bounded S r c w
  have balance : Γ ⊢[PRAAx] k + removed p w j ≐ H := shorter_height_balance p w j
  refine .andI (.impI ?_) (.impI ?_)
  · have height' : ((removed p w j ≐ zero) :: Γ).map Fm.shift ⊢[PRAAx] _ :=
      (balance.wk.eqSymm.eqTrans ((congrAdd (.eqRefl k) Prf.hyp0).eqTrans (add_zero k))).shift
    have hj' := hj.shift; have jp' := jp.shift; have h' := h.shift
    have cb' := cb.shift; have cw' := cw.shift; have restored' := restored.shift; have col' := col.shift
    unfold rowAbsent
    refine .allI (.impI ?_)
    simp [Fm.shift, Syn.shift, subst_familyAt, H, k, U, W, p, d] at height' hj' jp' h' cb' cw' restored' col' ⊢
    have short := lt_congr (.eqRefl (var 0)) height'.wk Prf.hyp0
    have oldBound := table_rows_below_at _ _ _ _ _ (var 0) (table_rows_below _ _)
      cb'.wk.wk cw'.wk.wk hj'.wk.wk (lt_congr (.eqRefl _) h'.wk.wk.eqSymm short)
    exact .impI (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0.eqSymm
      (lt_congr ((entry_congr col'.wk.wk (.eqRefl (var 0))).eqTrans
        (border_filling_prefix_below _ _ _ _ _ (var 0) _ jp'.wk.wk short restored'.wk.wk oldBound)).eqSymm
        (.eqRefl _) oldBound).wk))
  · have height : (removed p w j ≐ one) :: Γ ⊢[PRAAx] H ≐ succ k :=
      balance.wk.eqSymm.eqTrans ((congrAdd (.eqRefl k) Prf.hyp0).eqTrans
        ((add_succ k zero).eqTrans (congrSucc (add_zero k))))
    have last : (removed p w j ≐ one) :: Γ ⊢[PRAAx] lt k H :=
      lt_congr (.eqRefl _) height.eqSymm (Order.lt_succ_of_le (le_refl _))
    exact (entry_congr col.wk (.eqRefl k)).eqTrans
      ((border_filling_last p w X W j jp.wk last).eqTrans restored.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRemovedRow
