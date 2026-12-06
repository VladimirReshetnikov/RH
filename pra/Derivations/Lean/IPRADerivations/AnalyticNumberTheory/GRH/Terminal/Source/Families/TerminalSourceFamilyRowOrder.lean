import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowBounds

/-!
# Uniform strict global row order in the compiled source table

The bounded induction covers every cell and every ordered pair of
positions of each live column. The previous stage provides strict
order on both old positions and a row bound below the appended row.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRowOrder

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ subst_succ subst_zero)
open LeanProofs.IPRA (lt_zero_absurd)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct distinctFrom)
open TerminalBorderingColumns (columnCount heightAt shorterHeight input_column_count input_height_at)
open TerminalBorderingRowOrder (border_filling_row_order)
open TerminalInterlacingWords (interlacingWords)
open TerminalSourceFamilyTable (tableSize familyAt familyTable childAddress childAt childTable restoreRows
  columns profile subst_tableSize subst_columns restore_rows_at)
open TerminalSourceFamilyTableBounds (child_address_bounded)
open TerminalSourceFamilyBranchLookup (memberBranch memberChild family_at_succ_branch_at)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_tableRowHeight subst_familyAt
  table_rows_below table_rows_below_at table_child_height)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnRowsOrdered (S c P j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (tableRowHeight S c j)) ⟶ .all (lt (var 0) (var 1) ⟶
    let C := Syn.shift (Syn.shift (entry P j))
    lt (entry C (var 0)) (entry C (var 1))))

def wordRowsOrdered (S c P : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (columns S)) ⟶ columnRowsOrdered (Syn.shift S) (Syn.shift c) (Syn.shift P) (var 0))

def cellRowsOrdered (S r c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (length (familyAt S r c))) ⟶
    wordRowsOrdered (Syn.shift S) (Syn.shift c) (entry (familyAt (Syn.shift S) (Syn.shift r) (Syn.shift c)) (var 0)))

/-- Global rows increase strictly with the ordinal of each live position. -/
def tableRowsOrdered (S r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (tableSize S)) ⟶ cellRowsOrdered (Syn.shift S) (Syn.shift r) (var 0))

ipra_subst columnRowsOrdered [subst_up_shift', subst_lt, subst_tableRowHeight, subst_entry]
ipra_subst wordRowsOrdered [subst_up_shift', subst_lt, subst_columns, subst_columnRowsOrdered]
ipra_subst cellRowsOrdered [subst_up_shift', subst_lt, subst_length, subst_familyAt, subst_entry, subst_wordRowsOrdered]
ipra_subst tableRowsOrdered [subst_up_shift', subst_lt, subst_tableSize, subst_cellRowsOrdered]

private def rowsOrderedSyntax (S r : PTm n) : BFm n :=
  let S₁ := Syn.shift S
  let S₂ := Syn.shift S₁
  let S₃ := Syn.shift S₂
  let c₁ := var 0
  let c₂ := Syn.shift c₁
  let c₃ := Syn.shift c₂
  let P₂ := entry (familyAt S₂ (Syn.shift (Syn.shift r)) c₂) (var 0)
  let C₃ := entry (Syn.shift P₂) (var 0)
  let C₅ := Syn.shift (Syn.shift C₃)
  .all (tableSize S) (.all (length (familyAt S₁ (Syn.shift r) c₁))
    (.all (columns S₂) (.all (tableRowHeight S₃ c₃ (var 0)) (.all (var 0)
      (.lt (entry C₅ (var 0)) (entry C₅ (var 1)))))))

private theorem rows_ordered_formula (S r : PTm n) : formula (rowsOrderedSyntax S r) = tableRowsOrdered S r := by
  simp only [rowsOrderedSyntax, tableRowsOrdered, cellRowsOrdered, wordRowsOrdered, columnRowsOrdered, formula,
    BFm.lt, BFm.le, lt, le, subst_length, subst_familyAt, subst_columns, subst_tableRowHeight, Syn.shift,
    subst_entry, Syn.subst_var]
  rfl

theorem table_rows_ordered_at (S r c t j a b : PTm n) (all : Γ ⊢[PRAAx] tableRowsOrdered S r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S r c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (ab : Γ ⊢[PRAAx] lt a b)
    (hb : Γ ⊢[PRAAx] lt b (tableRowHeight S c j)) :
    let C := entry (entry (familyAt S r c) t) j
    Γ ⊢[PRAAx] lt (entry C a) (entry C b) := by
  have hc' : Γ ⊢[PRAAx] cellRowsOrdered S r c := by ipra_elim all at c with [hc] using [tableRowsOrdered]
  have ht' : Γ ⊢[PRAAx] wordRowsOrdered S c (entry (familyAt S r c) t) := by
    ipra_elim hc' at t with [ht] using [cellRowsOrdered, subst_familyAt]
  let P := entry (familyAt S r c) t
  have hj' : Γ ⊢[PRAAx] columnRowsOrdered S c P j := by ipra_elim ht' at j with [hj] using [wordRowsOrdered]
  have atOne : Syn.up (Syn.inst b) (1 : Fin (n+2)) = Syn.shift b := rfl
  have hb' : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift b) ⟶
      lt (entry (Syn.shift (entry P j)) (var 0)) (entry (Syn.shift (entry P j)) (Syn.shift b))) := by
    ipra_elim hj' at b with [hb] using [columnRowsOrdered, subst_up_shift', Syn.up_zero, atOne]
  ipra_elim hb' at a with [ab]

private theorem seed_rows_ordered_at (S c t j a b : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S zero c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (hb : Γ ⊢[PRAAx] lt b (tableRowHeight S c j)) :
    let C := entry (entry (familyAt S zero c) t) j
    Γ ⊢[PRAAx] lt (entry C a) (entry C b) :=
  lt_zero_absurd _ (table_rows_below_at S zero c t j b (table_rows_below S zero) hc ht hj hb)

private theorem next_rows_ordered_at (S r c t j a b : PTm n) (all : Γ ⊢[PRAAx] tableRowsOrdered S r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (ab : Γ ⊢[PRAAx] lt a b)
    (hb : Γ ⊢[PRAAx] lt b (tableRowHeight S c j)) :
    let C := entry (entry (familyAt S (succ r) c) t) j
    Γ ⊢[PRAAx] lt (entry C a) (entry C b) := by
  let p := profile S r c
  let X := restoreRows S r
  let T := familyTable S r
  let Q := childTable T p
  let z := memberBranch p X Q t
  let i := memberChild p X Q t
  let w := entry (interlacingWords p) z
  let W := entry (childAt T p z) i
  let d := childAddress p w
  let k := shorterHeight p w j
  have read := family_at_succ_branch_at S r c t hc ht
  have jp : Γ ⊢[PRAAx] lt j (columnCount p) :=
    lt_congr (.eqRefl _) (input_column_count _ _ _ _ _).eqSymm hj
  have bp : Γ ⊢[PRAAx] lt b (heightAt p j) :=
    lt_congr (.eqRefl _) (input_height_at _ _ _ _ _ _).eqSymm hb
  have cd : Γ ⊢[PRAAx] lt d (tableSize S) := child_address_bounded S r c w
  have height := table_child_height S r c w j hj
  have below := table_rows_below (Γ := Γ) S r
  have old (s : PTm n) : Γ ⊢[PRAAx] lt s k ⟶ lt (entry (entry W j) s) r := by
    ipra_enter [hs] with [below, cd, r21 := read.andE₂.andE₁, hj, height]
    exact table_rows_below_at S r d i j s below cd r21 hj
      (lt_congr (.eqRefl _) height.eqSymm hs)
  have oldOrder : Γ ⊢[PRAAx] lt b k ⟶ lt (entry (entry W j) a) (entry (entry W j) b) := by
    ipra_enter [hb'] with [all, cd, r21 := read.andE₂.andE₁, hj, ab, height]
    exact table_rows_ordered_at S r d i j a b all cd r21 hj ab
      (lt_congr (.eqRefl _) height.eqSymm hb')
  have ordered := border_filling_row_order p w X W j a b r jp ab bp (restore_rows_at S r j hj) (old a) (old b) oldOrder
  have col := entry_congr read.andE₂.andE₂ (.eqRefl j)
  exact lt_congr (entry_congr col (.eqRefl a)).eqSymm (entry_congr col (.eqRefl b)).eqSymm ordered

private abbrev shiftFive (x : PTm n) : PTm (n + 5) := Syn.shift (Syn.shift (Syn.shift (Syn.shift (Syn.shift x))))

private def orderSite (Γ : List (Fm PTm n)) (S r : PTm n) : List (Fm PTm (n + 5)) :=
  lt (var 0) (var 1) ::
  lt (var 1) (tableRowHeight (shiftFive S) (var 4) (var 2)) ::
  lt (var 2) (columns (shiftFive S)) ::
  lt (var 3) (length (familyAt (shiftFive S) (shiftFive r) (var 4))) ::
  lt (var 4) (tableSize (shiftFive S)) ::
  ((((Γ.map Fm.shift).map Fm.shift).map Fm.shift).map Fm.shift).map Fm.shift

private theorem table_rows_ordered_intro (S r : PTm n)
    (prove :
      let C := entry (entry (familyAt (shiftFive S) (shiftFive r) (var 4)) (var 3)) (var 2)
      orderSite Γ S r ⊢[PRAAx] lt (entry C (var 0)) (entry C (var 1))) :
    Γ ⊢[PRAAx] tableRowsOrdered S r := by
  unfold tableRowsOrdered cellRowsOrdered wordRowsOrdered columnRowsOrdered
  refine .allI (.impI (.allI (.impI (.allI (.impI (.allI (.impI (.allI (.impI ?_)))))))))
  simp only [List.map_cons, Fm.shift, Syn.shift, subst_lt, subst_entry, subst_length,
    subst_familyAt, subst_tableSize, subst_columns, subst_tableRowHeight, Syn.subst_var]
  exact prove

private theorem seed_rows_ordered (S : PTm n) : Γ ⊢[PRAAx] tableRowsOrdered S zero := by
  refine table_rows_ordered_intro S zero ?_
  simpa only [orderSite, shiftFive, Syn.shift, subst_zero] using
    seed_rows_ordered_at (Γ := orderSite Γ S zero) (shiftFive S) (var 4) (var 3) (var 2) (var 0) (var 1)
      Prf.hyp0.wk.wk.wk.wk
      (by simpa only [orderSite, shiftFive, Syn.shift, subst_zero] using Prf.hyp3)
      Prf.hyp2 Prf.hyp1

private theorem next_rows_ordered (S r : PTm n) (prev : Γ ⊢[PRAAx] tableRowsOrdered S r) :
    Γ ⊢[PRAAx] tableRowsOrdered S (succ r) := by
  refine table_rows_ordered_intro S (succ r) ?_
  have prev' : orderSite Γ S (succ r) ⊢[PRAAx] tableRowsOrdered (shiftFive S) (shiftFive r) := by
    simpa only [orderSite, shiftFive, Fm.shift, Syn.shift, subst_tableRowsOrdered] using
      prev.shift.shift.shift.shift.shift.wk.wk.wk.wk.wk
  simpa only [shiftFive, Syn.shift, subst_succ] using
    next_rows_ordered_at (shiftFive S) (shiftFive r) (var 4) (var 3) (var 2) (var 0) (var 1) prev'
      Prf.hyp0.wk.wk.wk.wk
      (by simpa only [orderSite, shiftFive, Syn.shift, subst_succ] using Prf.hyp3)
      Prf.hyp2 Prf.hyp0 Prf.hyp1

/-- Every live compiled column has strictly increasing global rows,
uniformly in the packed shape and stage. -/
theorem table_rows_ordered (S r : PTm n) : Γ ⊢[PRAAx] tableRowsOrdered S r := by
  let P := tableRowsOrdered (Syn.shift S) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_tableRowsOrdered, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using seed_rows_ordered S
  have hs : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (repl (succ (var 0))) := by
    simpa only [P, subst_tableRowsOrdered, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using
      next_rows_ordered (Syn.shift S) (var 0) (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0)
  have all := induction_of_formula _ (rows_ordered_formula (Syn.shift S) (var 0)) h0 hs
  rw [rows_ordered_formula] at all
  ipra_elim all at r using [P, subst_tableRowsOrdered]

/-- Uniform distinctness in the format consumed by the determinant
row layout. -/
theorem table_rows_distinct_at (S r c t j : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S r c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] distinct (entry (entry (familyAt S r c) t) j) (tableRowHeight S c j) := by
  unfold distinct distinctFrom
  ipra_enter [hb, hab, heq] with [hc, ht, hj] using
    [subst_entry, subst_length, subst_familyAt, subst_tableSize, subst_columns, subst_tableRowHeight]
  let S' := Syn.shift (Syn.shift S)
  let r' := Syn.shift (Syn.shift r)
  let c' := Syn.shift (Syn.shift c)
  let t' := Syn.shift (Syn.shift t)
  let j' := Syn.shift (Syn.shift j)
  exact lt_irrefl _ _ (lt_congr (.eqRefl _) heq
    (table_rows_ordered_at S' r' c' t' j' (var 0) (var 1) (table_rows_ordered S' r') hc ht hj hab hb))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRowOrder
