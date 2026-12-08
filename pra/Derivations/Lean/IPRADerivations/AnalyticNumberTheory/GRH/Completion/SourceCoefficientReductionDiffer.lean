import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRemovedRow
import IPRADerivations.Foundations.LeastBoundedWitness

/-!
# Two source words differ at a live slot

`wordsDiffer S c W W'` says that the words `W` and `W'` of the cell with height ordinal `c` differ
at some column `j` below the column count and some position below the height of that column. It is
a quantifier-free formula: the column and the position are found by two bounded searches, and the
formula says that the outer search succeeds. `words_differ_intro` proves it from any differing
slot; `words_differ_elim` returns the slot found by the searches.

`removalDiffers p w w'` says in the same way that two interlacing words remove the eliminated row
from different columns, and `branchSeparationFormula` is the statement that two different branches
of one profile do so.

`removed_row_differ`: if the branches of two members of the next family differ in whether they
restore the eliminated row to one column, the two members differ at a live slot of that column.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionDiffer

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Search (mu search_found)
open LeanProofs.IPRA.Foundations.LeastBoundedWitness
  (fnd accepted_of_lt found_bit found_of_lt lt_of_found)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open TerminalBorderingColumns
  (columnCount subst_columnCount heightAt removed subst_removed shorterHeight removed_le_one
    shorter_height_balance input_column_count input_height_at)
open TerminalFillingRowProjection (rowAbsent)
open TerminalInterlacingWords
  (interlacingCount subst_interlacingCount interlacingWords subst_interlacingWords)
open TerminalSourceFamilyBranchLookup (memberBranch)
open TerminalSourceFamilyRemovedRow (family_at_succ_removed_row)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_tableRowHeight)
open TerminalSourceFamilyTable
  (tableSize profile familyAt familyTable childTable restoreRows columns subst_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Two rows differ at a position -/

private def neqBody : PTm 2 := eqb (entry (fstT (var 1)) (var 0)) (entry (sndT (var 1)) (var 0))

private theorem neq_body_at (R R' a : PTm n) :
    Γ ⊢[PRAAx] inst2 neqBody a (pairT R R') ≐ eqb (entry R a) (entry R' a) := by
  simp only [neqBody, inst2, subst_eqb, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (eqb (entry (var 0) (var 2)) (entry (var 1) (var 2)) : PTm 3)
    with [fst_pair R R', snd_pair R R', .eqRefl a]

/-- The first position below `h` at which the rows `R` and `R'` differ, or `h`. -/
def rowSlot (R R' h : PTm n) : PTm n := mu neqBody h (pairT R R')

ipra_subst rowSlot [subst_ap2, subst_pairT]

theorem row_slot_of_differ (R R' h a : PTm n) (ha : Γ ⊢[PRAAx] lt a h)
    (hne : Γ ⊢[PRAAx] neg (entry R a ≐ entry R' a)) : Γ ⊢[PRAAx] lt (rowSlot R R' h) h :=
  (search_found ((neq_body_at R R' a).eqTrans (eqb_of_ne hne)) ha).andE₁

theorem row_slot_differ (R R' h : PTm n) (found : Γ ⊢[PRAAx] lt (rowSlot R R' h) h) :
    Γ ⊢[PRAAx] neg (entry R (rowSlot R R' h) ≐ entry R' (rowSlot R R' h)) := by
  have off : Γ ⊢[PRAAx] eqb (entry R (rowSlot R R' h)) (entry R' (rowSlot R R' h)) ≐ zero :=
    (neq_body_at R R' _).eqSymm.eqTrans (accepted_of_lt found)
  exact .impI (succ_ne_zero' _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans off.wk))

/-! ## Two words differ at a live slot -/

/-- Zero exactly when column `j` of the two words differs at a live position. -/
def columnBit (S c W W' j : PTm n) : PTm n :=
  monus one (sg (monus (tableRowHeight S c j) (rowSlot (entry W j) (entry W' j) (tableRowHeight S c j))))

ipra_subst columnBit [PTm.subst_monus, sg, subst_ap1, subst_tableRowHeight, subst_rowSlot, subst_entry]

private def differBody : PTm 2 :=
  columnBit (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private def differData (S c W W' : PTm n) : PTm n := pairT (pairT S c) (pairT W W')

private theorem differ_body_at (S c W W' j : PTm n) :
    Γ ⊢[PRAAx] inst2 differBody j (differData S c W W') ≐ columnBit S c W W' j := by
  simp only [differBody, differData, inst2, subst_columnBit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have head := fst_pair (Γ := Γ) (pairT S c) (pairT W W')
  have tail := snd_pair (Γ := Γ) (pairT S c) (pairT W W')
  ipra_congr (columnBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [head.fstE, head.sndE, tail.fstE, tail.sndE, .eqRefl j] using [subst_columnBit]

/-- The first column below the column count at which the two words differ at a live position, or
the column count. -/
def differColumn (S c W W' : PTm n) : PTm n := mu differBody (columns S) (differData S c W W')

ipra_subst differColumn [subst_ap2, subst_columns, differData, subst_pairT]

/-- The first position of the column found by `differColumn` at which the two words differ. -/
def differSlot (S c W W' : PTm n) : PTm n :=
  rowSlot (entry W (differColumn S c W W')) (entry W' (differColumn S c W W'))
    (tableRowHeight S c (differColumn S c W W'))

/-- The two words differ at a live slot of the cell `c`. -/
def wordsDiffer (S c W W' : PTm n) : Fm PTm n := lt (differColumn S c W W') (columns S)

ipra_subst wordsDiffer [subst_lt, subst_differColumn, subst_columns]

theorem words_differ_QF (S c W W' : PTm n) : (wordsDiffer S c W W').QF := lt_QF _ _

/-- A differing live slot proves that the words differ. -/
theorem words_differ_intro (S c W W' j a : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (ha : Γ ⊢[PRAAx] lt a (tableRowHeight S c j))
    (hne : Γ ⊢[PRAAx] neg (entry (entry W j) a ≐ entry (entry W' j) a)) :
    Γ ⊢[PRAAx] wordsDiffer S c W W' := by
  have inner := row_slot_of_differ (entry W j) (entry W' j) (tableRowHeight S c j) a ha hne
  have bit : Γ ⊢[PRAAx] columnBit S c W W' j ≐ zero := by
    unfold columnBit
    exact (congrMonus (.eqRefl one) (found_of_lt inner)).eqTrans (monus_self one)
  exact (search_found ((differ_body_at S c W W' j).eqTrans bit) hj).andE₁

/-- Words that differ do so at the live slot found by the two searches. -/
theorem words_differ_elim (S c W W' : PTm n) (h : Γ ⊢[PRAAx] wordsDiffer S c W W') :
    let j := differColumn S c W W'
    let a := differSlot S c W W'
    Γ ⊢[PRAAx] lt j (columns S) ⋏ (lt a (tableRowHeight S c j) ⋏
      neg (entry (entry W j) a ≐ entry (entry W' j) a)) := by
  intro j a
  have bit : Γ ⊢[PRAAx] monus one (fnd neqBody (tableRowHeight S c j) (pairT (entry W j) (entry W' j))) ≐
      zero := (differ_body_at S c W W' j).eqSymm.eqTrans (accepted_of_lt h)
  have found : Γ ⊢[PRAAx] lt a (tableRowHeight S c j) := by
    refine .orE (found_bit (f := neqBody) (tableRowHeight S c j) (pairT (entry W j) (entry W' j))) ?_
      (lt_of_found Prf.hyp0)
    exact succ_ne_zero' _
      (((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one)).eqSymm.eqTrans bit.wk)
  exact h.andI (found.andI (row_slot_differ _ _ _ found))

/-! ## Two interlacing words remove the row from different columns -/

private def removalBody : PTm 2 :=
  eqb (removed (fstT (var 1)) (fstT (sndT (var 1))) (var 0))
    (removed (fstT (var 1)) (sndT (sndT (var 1))) (var 0))

private theorem removal_body_at (p w w' j : PTm n) :
    Γ ⊢[PRAAx] inst2 removalBody j (pairT p (pairT w w')) ≐ eqb (removed p w j) (removed p w' j) := by
  simp only [removalBody, inst2, subst_eqb, subst_removed, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) p (pairT w w')
  ipra_congr (eqb (removed (var 0) (var 1) (var 3)) (removed (var 0) (var 2) (var 3)) : PTm 4)
    with [fst_pair p (pairT w w'), tail.fstE, tail.sndE, .eqRefl j] using [subst_removed]

/-- The first column at which the two words differ in whether they remove a box, or the column
count. -/
def removalColumn (p w w' : PTm n) : PTm n := mu removalBody (columnCount p) (pairT p (pairT w w'))

ipra_subst removalColumn [subst_ap2, subst_columnCount, subst_pairT]

/-- The two interlacing words differ in whether they remove a box from some column. -/
def removalDiffers (p w w' : PTm n) : Fm PTm n := lt (removalColumn p w w') (columnCount p)

ipra_subst removalDiffers [subst_lt, subst_removalColumn, subst_columnCount]

theorem removal_differs_intro (p w w' j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columnCount p))
    (hne : Γ ⊢[PRAAx] neg (removed p w j ≐ removed p w' j)) : Γ ⊢[PRAAx] removalDiffers p w w' :=
  (search_found ((removal_body_at p w w' j).eqTrans (eqb_of_ne hne)) hj).andE₁

theorem removal_differs_elim (p w w' : PTm n) (h : Γ ⊢[PRAAx] removalDiffers p w w') :
    Γ ⊢[PRAAx] lt (removalColumn p w w') (columnCount p) ⋏
      neg (removed p w (removalColumn p w w') ≐ removed p w' (removalColumn p w w')) := by
  have off : Γ ⊢[PRAAx] eqb (removed p w (removalColumn p w w')) (removed p w' (removalColumn p w w')) ≐ zero :=
    (removal_body_at p w w' _).eqSymm.eqTrans (accepted_of_lt h)
  exact h.andI (.impI (succ_ne_zero' _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans off.wk)))

/-- Two different branches of the profile `var 0`, with ordinals `var 1 < var 2`, remove the
eliminated row from different columns. -/
def branchSeparationFormula : Fm PTm 3 :=
  lt (var 1) (var 2) ⟶ lt (var 2) (interlacingCount (var 0)) ⟶
    removalDiffers (var 0) (entry (interlacingWords (var 0)) (var 1))
      (entry (interlacingWords (var 0)) (var 2))

/-- Instantiate a closed derivation of the branch separation statement. -/
theorem separation_at (sep : ([] : List (Fm PTm 3)) ⊢[PRAAx] branchSeparationFormula)
    (p z z' : PTm n) (hz : Γ ⊢[PRAAx] lt z z') (hz' : Γ ⊢[PRAAx] lt z' (interlacingCount p)) :
    Γ ⊢[PRAAx] removalDiffers p (entry (interlacingWords p) z) (entry (interlacingWords p) z') := by
  have i := inst (Γ := Γ) sep (![p, z, z'] : Fin 3 → PTm n)
  simp only [branchSeparationFormula, Fm.subst_imp, subst_lt, subst_removalDiffers, subst_entry,
    subst_interlacingWords, subst_interlacingCount, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at i
  exact .impE (.impE i hz) hz'

/-! ## A different removal gives different members -/

theorem removed_zero_or_one (p w j : PTm n) :
    Γ ⊢[PRAAx] (removed p w j ≐ zero) ⋎ (removed p w j ≐ one) :=
  .orE (lt_or_eq_of_le (removed_le_one p w j))
    (.orI₁ (le_antisymm (Order.le_of_lt_succ Prf.hyp0) (zero_le _))) (.orI₂ Prf.hyp0)

/-- If the branch of member `t` restores the eliminated row to column `j` and the branch of member
`t'` does not, the two members of the next family differ at a live slot, in both orders. -/
theorem removed_row_differ (S r c t t' j : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (ht' : Γ ⊢[PRAAx] lt t' (length (familyAt S (succ r) c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S))
    (on : Γ ⊢[PRAAx] removed (profile S r c) (entry (interlacingWords (profile S r c))
      (memberBranch (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t)) j ≐ one)
    (off : Γ ⊢[PRAAx] removed (profile S r c) (entry (interlacingWords (profile S r c))
      (memberBranch (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t')) j ≐ zero) :
    Γ ⊢[PRAAx] wordsDiffer S c (entry (familyAt S (succ r) c) t) (entry (familyAt S (succ r) c) t') ⋏
      wordsDiffer S c (entry (familyAt S (succ r) c) t') (entry (familyAt S (succ r) c) t) := by
  let p := profile S r c
  let w := entry (interlacingWords p)
    (memberBranch p (restoreRows S r) (childTable (familyTable S r) p) t)
  let k := shorterHeight p w j
  let R := entry (entry (familyAt S (succ r) c) t) j
  let R' := entry (entry (familyAt S (succ r) c) t') j
  have last : Γ ⊢[PRAAx] entry R k ≐ r := (family_at_succ_removed_row S r c t j hc ht hj).andE₂.impE on
  have absent : Γ ⊢[PRAAx] rowAbsent R' (heightAt p j) r :=
    (family_at_succ_removed_row S r c t' j hc ht' hj).andE₁.impE off
  have height : Γ ⊢[PRAAx] heightAt p j ≐ succ k :=
    (shorter_height_balance p w j).eqSymm.eqTrans ((congrAdd (.eqRefl k) on).eqTrans
      ((add_succ k zero).eqTrans (congrSucc (add_zero k))))
  have kH : Γ ⊢[PRAAx] lt k (heightAt p j) :=
    lt_congr (.eqRefl _) height.eqSymm (Order.lt_succ_of_le (le_refl _))
  have other : Γ ⊢[PRAAx] neg (entry R' k ≐ r) := by
    ipra_elim absent at k with [kH] using [rowAbsent]
  have live : Γ ⊢[PRAAx] lt k (tableRowHeight S c j) :=
    lt_congr (.eqRefl _) (input_height_at _ _ _ _ _ _) kH
  have ne : Γ ⊢[PRAAx] neg (entry R k ≐ entry R' k) :=
    .impI (.impE other.wk (Prf.hyp0.eqSymm.eqTrans last.wk))
  have ne' : Γ ⊢[PRAAx] neg (entry R' k ≐ entry R k) :=
    .impI (.impE other.wk (Prf.hyp0.eqTrans last.wk))
  exact (words_differ_intro S c _ _ j k hj live ne).andI (words_differ_intro S c _ _ j k hj live ne')

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionDiffer
