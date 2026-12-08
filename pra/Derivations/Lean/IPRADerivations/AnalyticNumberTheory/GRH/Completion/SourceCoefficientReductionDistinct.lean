import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionDiffer
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowOrder

/-!
# The computed source family has no repeated word, given branch separation

`familyDistinct S q` says that in every cell of the family table with row count `q`, two members
at different positions differ at a live slot. It is a bounded formula.

`family_distinct`: for an arbitrary packed shape and row count, as terms in an arbitrary context,
`familyDistinct S q` is derivable, provided the closed formula
`SourceCoefficientReductionDiffer.branchSeparationFormula` is derivable (two different branches of
one profile remove the eliminated row from different columns). The proof is a bounded induction
on the row count over the recurrence of the table:

* two members of the same branch are borders of two different members of one child cell; these
  differ by the induction hypothesis at a slot that the border keeps;
* two members of different branches differ, by the separation statement, in whether the eliminated
  row is restored to some column, hence at a slot of that column.

The separation statement is the only hypothesis.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionDistinct

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length subst_length entry_congr flattenedPrefix subst_flattenedPrefix)
open LeanProofs.IPRA.Foundations.SequenceFlattenInverse (flatten_indices)
open SourceCoefficientReductionDiffer
  (wordsDiffer subst_wordsDiffer differColumn subst_differColumn differSlot words_differ_intro
    words_differ_elim removalDiffers removalColumn removal_differs_elim branchSeparationFormula
    separation_at removed_zero_or_one removed_row_differ)
open TerminalBorderingColumns
  (columnCount heightAt removed shorterHeight subst_shorterHeight shorter_height_balance
    input_column_count input_height_at)
open TerminalBorderingRowOrder (border_filling_prefix_below)
open TerminalInterlacingWords (interlacingCount interlacingWords)
open TerminalSourceFamilyBranchLookup (memberBranch memberChild family_at_succ_branch_at)
open TerminalSourceFamilyRowBounds
  (tableRowHeight subst_familyAt table_rows_below table_rows_below_at table_child_height)
open TerminalSourceFamilyStage (borderedBlocks)
open TerminalSourceFamilyTable
  (tableSize subst_tableSize profile familyAt familyTable childAddress subst_childAddress childAt
    subst_childAt childTable restoreRows restore_rows_at columns subst_columns family_at_zero
    family_at_succ seed_cell_length)
open TerminalSourceFamilyTableBounds (child_address_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The invariant -/

/-- Every member before position `t'` of the list `F` differs from the member at `t'`. -/
def earlierDiffer (S c F t' : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift t') ⟶
    wordsDiffer (Syn.shift S) (Syn.shift c) (entry (Syn.shift F) (var 0)) (entry (Syn.shift F) (Syn.shift t')))

/-- Two members at different positions of the cell `(q, c)` differ at a live slot. -/
def cellDistinct (S q c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (length (familyAt S q c))) ⟶
    earlierDiffer (Syn.shift S) (Syn.shift c) (familyAt (Syn.shift S) (Syn.shift q) (Syn.shift c)) (var 0))

/-- In every cell of the table with row count `q`, two members at different positions differ at a
live slot. -/
def familyDistinct (S q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (tableSize S)) ⟶ cellDistinct (Syn.shift S) (Syn.shift q) (var 0))

ipra_subst earlierDiffer [subst_up_shift', subst_lt, subst_wordsDiffer, subst_entry]
ipra_subst cellDistinct [subst_up_shift', subst_lt, subst_length, subst_familyAt, subst_earlierDiffer]
ipra_subst familyDistinct [subst_up_shift', subst_lt, subst_tableSize, subst_cellDistinct]

private def distinctSyntax (S q : PTm n) : BFm n :=
  let S₁ := Syn.shift S
  let S₃ := Syn.shift (Syn.shift S₁)
  let q₁ := Syn.shift q
  let c₁ : PTm (n + 1) := var 0
  let c₃ := Syn.shift (Syn.shift c₁)
  let F₃ := familyAt S₃ (Syn.shift (Syn.shift q₁)) c₃
  .all (tableSize S) (.all (length (familyAt S₁ q₁ c₁)) (.all (var 0)
    (.lt (differColumn S₃ c₃ (entry F₃ (var 0)) (entry F₃ (var 1))) (columns S₃))))

private theorem distinct_formula (S q : PTm n) : formula (distinctSyntax S q) = familyDistinct S q := by
  simp only [distinctSyntax, familyDistinct, cellDistinct, earlierDiffer, wordsDiffer, formula, BFm.lt, BFm.le,
    lt, le, subst_length, subst_familyAt, Syn.shift, Syn.subst_var]
  rfl

/-- Read the invariant at two positions of a cell. -/
theorem family_distinct_at (S q c t t' : PTm n) (all : Γ ⊢[PRAAx] familyDistinct S q)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht' : Γ ⊢[PRAAx] lt t' (length (familyAt S q c)))
    (htt : Γ ⊢[PRAAx] lt t t') :
    Γ ⊢[PRAAx] wordsDiffer S c (entry (familyAt S q c) t) (entry (familyAt S q c) t') := by
  have cell : Γ ⊢[PRAAx] cellDistinct S q c := by ipra_elim all at c with [hc] using [familyDistinct]
  have earlier : Γ ⊢[PRAAx] earlierDiffer S c (familyAt S q c) t' := by
    ipra_elim cell at t' with [ht'] using [cellDistinct, subst_familyAt]
  ipra_elim earlier at t with [htt] using [earlierDiffer]

/-! ## Two members of the same branch -/

/-- A slot at which the two children differ is a live slot at which the two borders differ. -/
private theorem child_slot_differ (S r c t t' j a : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (ht' : Γ ⊢[PRAAx] lt t' (length (familyAt S (succ r) c)))
    (same : Γ ⊢[PRAAx] memberBranch (profile S r c) (restoreRows S r)
        (childTable (familyTable S r) (profile S r c)) t ≐
      memberBranch (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t')
    (hj : Γ ⊢[PRAAx] lt j (columns S))
    (ha : Γ ⊢[PRAAx] lt a (tableRowHeight S (childAddress (profile S r c)
      (entry (interlacingWords (profile S r c)) (memberBranch (profile S r c) (restoreRows S r)
        (childTable (familyTable S r) (profile S r c)) t))) j))
    (hne : Γ ⊢[PRAAx] neg
      (entry (entry (entry (childAt (familyTable S r) (profile S r c)
          (memberBranch (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t))
          (memberChild (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t)) j) a ≐
        entry (entry (entry (childAt (familyTable S r) (profile S r c)
          (memberBranch (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t'))
          (memberChild (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t')) j) a)) :
    Γ ⊢[PRAAx] wordsDiffer S c (entry (familyAt S (succ r) c) t) (entry (familyAt S (succ r) c) t') := by
  let p := profile S r c
  let T := familyTable S r
  let X := restoreRows S r
  let Q := childTable T p
  let z := memberBranch p X Q t
  let z' := memberBranch p X Q t'
  let i := memberChild p X Q t
  let i' := memberChild p X Q t'
  let w := entry (interlacingWords p) z
  let w' := entry (interlacingWords p) z'
  let W := entry (childAt T p z) i
  let W' := entry (childAt T p z') i'
  have read := family_at_succ_branch_at S r c t hc ht
  have read' := family_at_succ_branch_at S r c t' hc ht'
  have wEq : Γ ⊢[PRAAx] w ≐ w' := entry_congr (.eqRefl _) same
  have jp : Γ ⊢[PRAAx] lt j (columnCount p) :=
    lt_congr (.eqRefl _) (input_column_count _ _ _ _ _).eqSymm hj
  have restored : Γ ⊢[PRAAx] entry X j ≐ r := restore_rows_at S r j hj
  have ak : Γ ⊢[PRAAx] lt a (shorterHeight p w j) :=
    lt_congr (.eqRefl _) (table_child_height S r c w j hj) ha
  have shortEq : Γ ⊢[PRAAx] shorterHeight p w j ≐ shorterHeight p w' j := by
    ipra_congr (shorterHeight (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, wEq, .eqRefl j]
      using [subst_shorterHeight]
  have ak' : Γ ⊢[PRAAx] lt a (shorterHeight p w' j) := lt_congr (.eqRefl _) shortEq ak
  have ha' : Γ ⊢[PRAAx] lt a (tableRowHeight S (childAddress p w') j) :=
    lt_congr (.eqRefl _) (table_child_height S r c w' j hj).eqSymm ak'
  have old : Γ ⊢[PRAAx] lt (entry (entry W j) a) r :=
    table_rows_below_at S r (childAddress p w) i j a (table_rows_below S r)
      (child_address_bounded S r c w) read.andE₂.andE₁ hj ha
  have old' : Γ ⊢[PRAAx] lt (entry (entry W' j) a) r :=
    table_rows_below_at S r (childAddress p w') i' j a (table_rows_below S r)
      (child_address_bounded S r c w') read'.andE₂.andE₁ hj ha'
  have e : Γ ⊢[PRAAx] entry (entry (entry (familyAt S (succ r) c) t) j) a ≐ entry (entry W j) a :=
    (entry_congr (entry_congr read.andE₂.andE₂ (.eqRefl j)) (.eqRefl a)).eqTrans
      (border_filling_prefix_below p w X W j a r jp ak restored old)
  have e' : Γ ⊢[PRAAx] entry (entry (entry (familyAt S (succ r) c) t') j) a ≐ entry (entry W' j) a :=
    (entry_congr (entry_congr read'.andE₂.andE₂ (.eqRefl j)) (.eqRefl a)).eqTrans
      (border_filling_prefix_below p w' X W' j a r jp ak' restored old')
  have shortLe : Γ ⊢[PRAAx] le (shorterHeight p w j) (heightAt p j) :=
    le_of_eq_add (shorter_height_balance p w j).eqSymm
  have live : Γ ⊢[PRAAx] lt a (tableRowHeight S c j) :=
    lt_congr (.eqRefl _) (input_height_at _ _ _ _ _ _) (lt_of_lt_of_le ak shortLe)
  have ne : Γ ⊢[PRAAx] neg (entry (entry (entry (familyAt S (succ r) c) t) j) a ≐
      entry (entry (entry (familyAt S (succ r) c) t') j) a) :=
    .impI (.impE hne.wk (e.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans e'.wk)))
  exact words_differ_intro S c _ _ j a hj live ne

/-- Two members of one branch with different child ordinals differ at a live slot. The hypothesis
`order` says which child comes first; `earlier = true` means the child of `t` does. -/
private theorem same_branch_ordered (earlier : Bool) (S r c t t' : PTm n)
    (prev : Γ ⊢[PRAAx] familyDistinct S r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (ht' : Γ ⊢[PRAAx] lt t' (length (familyAt S (succ r) c)))
    (same : Γ ⊢[PRAAx] memberBranch (profile S r c) (restoreRows S r)
        (childTable (familyTable S r) (profile S r c)) t ≐
      memberBranch (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t')
    (order : Γ ⊢[PRAAx]
      if earlier then
        lt (memberChild (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t)
          (memberChild (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t')
      else
        lt (memberChild (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t')
          (memberChild (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t)) :
    Γ ⊢[PRAAx] wordsDiffer S c (entry (familyAt S (succ r) c) t) (entry (familyAt S (succ r) c) t') := by
  let p := profile S r c
  let T := familyTable S r
  let X := restoreRows S r
  let Q := childTable T p
  let z := memberBranch p X Q t
  let z' := memberBranch p X Q t'
  let i := memberChild p X Q t
  let i' := memberChild p X Q t'
  let w := entry (interlacingWords p) z
  let d := childAddress p w
  let G := familyAt S r d
  have read := family_at_succ_branch_at S r c t hc ht
  have read' := family_at_succ_branch_at S r c t' hc ht'
  have same' : Γ ⊢[PRAAx] z ≐ z' := same
  have famEq : Γ ⊢[PRAAx] childAt T p z' ≐ childAt T p z := by
    ipra_congr (childAt (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl T, .eqRefl p, same'.eqSymm]
      using [subst_childAt]
  have hi : Γ ⊢[PRAAx] lt i (length G) := read.andE₂.andE₁
  have hi' : Γ ⊢[PRAAx] lt i' (length G) := lt_congr (.eqRefl _) (congrFst famEq) read'.andE₂.andE₁
  have cd : Γ ⊢[PRAAx] lt d (tableSize S) := child_address_bounded S r c w
  cases earlier with
  | true =>
    have differ := family_distinct_at S r d i i' prev cd hi' order
    have slot := words_differ_elim S d (entry G i) (entry G i') differ
    let j := differColumn S d (entry G i) (entry G i')
    let a := differSlot S d (entry G i) (entry G i')
    have hne : Γ ⊢[PRAAx] neg (entry (entry (entry G i) j) a ≐ entry (entry (entry (childAt T p z') i') j) a) :=
      .impI (.impE slot.andE₂.andE₂.wk (Prf.hyp0.eqTrans
        (entry_congr (entry_congr (entry_congr famEq (.eqRefl i')) (.eqRefl j)) (.eqRefl a)).wk))
    exact child_slot_differ S r c t t' j a hc ht ht' same slot.andE₁ slot.andE₂.andE₁ hne
  | false =>
    have differ := family_distinct_at S r d i' i prev cd hi order
    have slot := words_differ_elim S d (entry G i') (entry G i) differ
    let j := differColumn S d (entry G i') (entry G i)
    let a := differSlot S d (entry G i') (entry G i)
    have hne : Γ ⊢[PRAAx] neg (entry (entry (entry G i) j) a ≐ entry (entry (entry (childAt T p z') i') j) a) :=
      .impI (.impE slot.andE₂.andE₂.wk ((Prf.hyp0.eqTrans
        (entry_congr (entry_congr (entry_congr famEq (.eqRefl i')) (.eqRefl j)) (.eqRefl a)).wk).eqSymm))
    exact child_slot_differ S r c t t' j a hc ht ht' same slot.andE₁ slot.andE₂.andE₁ hne

/-! ## Two members of different branches -/

/-- Two members whose branches have ordinals in increasing order differ at a live slot, in both
orders. -/
private theorem different_branch_differ (sep : ([] : List (Fm PTm 3)) ⊢[PRAAx] branchSeparationFormula)
    (S r c t t' : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (ht' : Γ ⊢[PRAAx] lt t' (length (familyAt S (succ r) c)))
    (order : Γ ⊢[PRAAx] lt
      (memberBranch (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t)
      (memberBranch (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t')) :
    Γ ⊢[PRAAx] wordsDiffer S c (entry (familyAt S (succ r) c) t) (entry (familyAt S (succ r) c) t') ⋏
      wordsDiffer S c (entry (familyAt S (succ r) c) t') (entry (familyAt S (succ r) c) t) := by
  let p := profile S r c
  let Q := childTable (familyTable S r) p
  let z := memberBranch p (restoreRows S r) Q t
  let z' := memberBranch p (restoreRows S r) Q t'
  let w := entry (interlacingWords p) z
  let w' := entry (interlacingWords p) z'
  have read' := family_at_succ_branch_at S r c t' hc ht'
  have split := removal_differs_elim p w w' (separation_at sep p z z' order read'.andE₁)
  let J := removalColumn p w w'
  have hJ : Γ ⊢[PRAAx] lt J (columns S) := lt_congr (.eqRefl _) (input_column_count _ _ _ _ _) split.andE₁
  refine .orE (removed_zero_or_one p w J) ?_ ?_ <;> refine .orE (removed_zero_or_one p w' J) ?_ ?_
  · exact .botE _ (.impE split.andE₂.wk.wk (Prf.hyp1.eqTrans Prf.hyp0.eqSymm))
  · have both := removed_row_differ S r c t' t J hc.wk.wk ht'.wk.wk ht.wk.wk hJ.wk.wk Prf.hyp0 Prf.hyp1
    exact both.andE₂.andI both.andE₁
  · exact removed_row_differ S r c t t' J hc.wk.wk ht.wk.wk ht'.wk.wk hJ.wk.wk Prf.hyp1 Prf.hyp0
  · exact .botE _ (.impE split.andE₂.wk.wk (Prf.hyp1.eqTrans Prf.hyp0.eqSymm))

/-! ## The step and the induction -/

private theorem next_differ (sep : ([] : List (Fm PTm 3)) ⊢[PRAAx] branchSeparationFormula)
    (S r c t t' : PTm n) (prev : Γ ⊢[PRAAx] familyDistinct S r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht' : Γ ⊢[PRAAx] lt t' (length (familyAt S (succ r) c))) (htt : Γ ⊢[PRAAx] lt t t') :
    Γ ⊢[PRAAx] wordsDiffer S c (entry (familyAt S (succ r) c) t) (entry (familyAt S (succ r) c) t') := by
  let p := profile S r c
  let X := restoreRows S r
  let Q := childTable (familyTable S r) p
  let outer := borderedBlocks p X Q
  let z := memberBranch p X Q t
  let z' := memberBranch p X Q t'
  let i := memberChild p X Q t
  let i' := memberChild p X Q t'
  have ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)) := lt_of_lt_of_le htt (le_of_lt ht')
  have stage := family_at_succ (Γ := Γ) S r c hc
  have idx := (flatten_indices outer t (lt_congr (.eqRefl _) (congrFst stage) ht)).andE₂.andE₂
  have idx' := (flatten_indices outer t' (lt_congr (.eqRefl _) (congrFst stage) ht')).andE₂.andE₂
  refine .orE (lt_or_le z z') ?_ ?_
  · exact (different_branch_differ sep S r c t t' hc.wk ht.wk ht'.wk Prf.hyp0).andE₁
  · refine .orE (lt_or_eq_of_le (Prf.hyp0 : (le z' z) :: Γ ⊢[PRAAx] le z' z)) ?_ ?_
    · exact (different_branch_differ sep S r c t' t hc.wk.wk ht'.wk.wk ht.wk.wk Prf.hyp0).andE₂
    · have same : (z' ≐ z) :: (le z' z) :: Γ ⊢[PRAAx] z ≐ z' := Prf.hyp0.eqSymm
      have prefixEq : (z' ≐ z) :: (le z' z) :: Γ ⊢[PRAAx] flattenedPrefix outer z ≐ flattenedPrefix outer z' := by
        ipra_congr (flattenedPrefix (var 0) (var 1) : PTm 2) with [.eqRefl outer, same]
          using [subst_flattenedPrefix]
      have childNe : (z' ≐ z) :: (le z' z) :: Γ ⊢[PRAAx] neg (i ≐ i') :=
        .impI (lt_irrefl _ _ (lt_congr
          (idx.wk.wk.wk.eqTrans ((congrAdd prefixEq.wk Prf.hyp0).eqTrans idx'.wk.wk.wk.eqSymm)) (.eqRefl t')
          htt.wk.wk.wk))
      refine .orE (lt_or_le i i') ?_ ?_
      · exact same_branch_ordered true S r c t t' prev.wk.wk.wk hc.wk.wk.wk ht.wk.wk.wk ht'.wk.wk.wk same.wk Prf.hyp0
      · refine .orE (lt_or_eq_of_le (Prf.hyp0 : (le i' i) :: (z' ≐ z) :: (le z' z) :: Γ ⊢[PRAAx] le i' i)) ?_ ?_
        · exact same_branch_ordered false S r c t t' prev.wk.wk.wk.wk hc.wk.wk.wk.wk ht.wk.wk.wk.wk
            ht'.wk.wk.wk.wk same.wk.wk Prf.hyp0
        · exact .botE _ (.impE childNe.wk.wk Prf.hyp0.eqSymm)

private theorem seed_distinct (S : PTm n) : Γ ⊢[PRAAx] familyDistinct S zero := by
  unfold familyDistinct cellDistinct earlierDiffer
  ipra_enter [hc, ht', htt] using [subst_familyAt, subst_wordsDiffer]
  have len := (congrFst (family_at_zero _ _ hc)).eqTrans (seed_cell_length _ _)
  have small := lt_of_lt_of_le (lt_congr (.eqRefl _) len ht') (Common.eqb_le_one _ _)
  exact lt_zero_absurd _ (lt_of_lt_of_le htt (Order.le_of_lt_succ small))

private theorem next_distinct (sep : ([] : List (Fm PTm 3)) ⊢[PRAAx] branchSeparationFormula)
    (S r : PTm n) (prev : Γ ⊢[PRAAx] familyDistinct S r) : Γ ⊢[PRAAx] familyDistinct S (succ r) := by
  unfold familyDistinct cellDistinct earlierDiffer
  ipra_enter [hc, ht', htt] with [prev] using [subst_familyAt, subst_wordsDiffer, subst_familyDistinct]
  exact next_differ sep _ _ _ _ _ prev hc ht' htt

/-- The computed family has no repeated word, for an arbitrary packed shape and row count,
provided that different branches of a profile remove the eliminated row from different columns. -/
theorem family_distinct (sep : ([] : List (Fm PTm 3)) ⊢[PRAAx] branchSeparationFormula)
    (S q : PTm n) : Γ ⊢[PRAAx] familyDistinct S q := by
  let P := familyDistinct (Syn.shift S) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_familyDistinct, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      seed_distinct S
  have hs : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (repl (succ (var 0))) := by
    simpa only [P, subst_familyDistinct, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using
      next_distinct sep (Syn.shift S) (var 0) (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0)
  have all := induction_of_formula _ (distinct_formula (Syn.shift S) (var 0)) h0 hs
  rw [distinct_formula] at all
  ipra_elim all at q

/-- Two members at different positions of a cell differ at a live slot, in either order. -/
theorem family_members_differ (sep : ([] : List (Fm PTm 3)) ⊢[PRAAx] branchSeparationFormula)
    (S q c t t' : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht' : Γ ⊢[PRAAx] lt t' (length (familyAt S q c))) (htt : Γ ⊢[PRAAx] lt t t') :
    Γ ⊢[PRAAx] wordsDiffer S c (entry (familyAt S q c) t) (entry (familyAt S q c) t') :=
  family_distinct_at S q c t t' (family_distinct sep S q) hc ht' htt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionDistinct
