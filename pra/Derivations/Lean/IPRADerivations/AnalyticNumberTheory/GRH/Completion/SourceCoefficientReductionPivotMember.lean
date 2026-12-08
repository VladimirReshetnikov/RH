import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotLayout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionCellDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionDistinct
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawBranchLayout

/-!
# The filling of a family member, its pivot degree, and the border layout of a member and its child

A member of the cell `(q, c)` of the family table of a packed shape `S` is a word `W`: for each
column `j` the list `W[j]` of the global rows placed in the column, of length
`tableRowHeight S c j`.

Terms:

* `memberFilling S c W`: the filling whose column `j` is the pair of the label matrix
  `(a, k) ↦ pairT W[j][a] k` and the height `tableRowHeight S c j`;
* `columnPivot b V h`: the sum of `b ^ pairT V[a] a` over `a < h`, the Kronecker exponent of the
  diagonal term of the minor of one column;
* `pivotPrefix S b c W J`, `pivotDegree S b c W`: the sum of the column pivots of the first `J`
  columns, and of all `columns S` columns;
* `stageLabelBound S r`: `pairT r (horizon S) + 1`, a bound for the labels of the cells with row
  count `r + 1`;
* `heightTotal S c`: the sum of the heights of the cell `c`.

For a member index `t` of the cell `(r + 1, c)`, with `p = profile S r c`:

* `branchIndex S r c t`, `childIndex S r c t`: the branch of the member and its position in the
  child cell; `rawBranchWord S r c t` is the interlacing word of the branch;
* `childCell S r c t`: the height ordinal of the child cell;
* `memberWord S r c t`, `childWord S r c t`: the member and the child member that it borders.

Statements, for arbitrary terms in an arbitrary context, with `c` in the table and `t` a member
index of the cell `(r + 1, c)`:

* `member_border_layout`: the filling of the member and the filling of its child are in border
  layout (`SourceCoefficientReductionPivotLayout.borderLayout`) for the branch word, the rows of
  the member, the restored row `r` and the label bound `stageLabelBound S r`;
* `pivot_degree_border`: the pivot degree of the member is the pivot degree of its child plus the
  top exponent `topPrefix b p w r (columnCount p)` of the branch;
* `height_total_prefix`, `height_total_child`: the height total is the height prefix sum of the
  profile at its column count, and the height total of a child cell is at most that of its parent;
* `member_branch_le`, `member_child_lt`: the branch index is monotone in the member index, and
  inside one branch the child index is strictly monotone;
* `member_child_live`: the branch index, the child index and the child cell are in range.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotMember

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (entriesEqual subst_entriesEqual entries_at distinct subst_distinct)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length subst_length entry_congr flattenedPrefix subst_flattenedPrefix)
open LeanProofs.IPRA.Foundations.SequenceFlattenInverse (flatten_indices flatten_position_lt_of_block_lt)
open SourceCoefficientReductionCellDiagram (labelMatrix subst_labelMatrix label_matrix_at)
open SourceCoefficientReductionDiffer (removed_zero_or_one)
open SourceCoefficientReductionPivotLayout (borderColumn borderLayout rowLabelsBelow rowLabelsBelowAt)
open SourceCoefficientReductionPivotPrefix
  (topAtom topBody topPrefix subst_topPrefix top_prefix_zero top_prefix_succ heightBody heightPrefix
    height_body_at)
open TerminalBorderingColumns
  (columnCount subst_columnCount heightAt subst_heightAt removed shorterHeight subst_shorterHeight
    shorter_height_balance input_column_count input_height_at)
open TerminalBorderingRowOrder (border_filling_prefix_below)
open TerminalBorderingSelectedLabel (pairedPrefix)
open TerminalInterlacingWords (interlacingCount interlacingWords)
open TerminalSourceFamilyBranchLookup
  (memberBranch subst_memberBranch memberChild subst_memberChild family_at_succ_branch_at)
open TerminalSourceFamilyRemovedRow (family_at_succ_removed_row)
open TerminalSourceFamilyRowBounds
  (tableRowHeight subst_tableRowHeight subst_familyAt table_rows_below table_rows_below_at table_child_height)
open TerminalSourceFamilyRowOrder (table_rows_distinct_at)
open TerminalSourceFamilyStage (borderedBlocks)
open TerminalSourceFamilyTable
  (tableSize subst_tableSize profile subst_profile familyAt familyTable subst_familyTable childAddress
    subst_childAddress childTable subst_childTable restoreRows subst_restoreRows restore_rows_at columns
    subst_columns horizon subst_horizon family_at_succ)
open TerminalSourceFamilyTableBounds (child_address_bounded)
open TerminalSourceHeightWords (decoded_heights_bounded bounded_height_at)
open TerminalSourceRawBranchLayout (rawBranchWord subst_rawBranchWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The filling of a word -/

/-- Column `j` of the filling of the word `W` in the cell `c`. -/
def memberColumn (S c W j : PTm n) : PTm n :=
  pairT (labelMatrix (entry W j) (tableRowHeight S c j)) (tableRowHeight S c j)

ipra_subst memberColumn [subst_pairT, subst_labelMatrix, subst_entry, subst_tableRowHeight]

/-- The entry program of `memberFilling`. -/
def memberBody : PTm 2 := memberColumn (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The filling of the word `W` in the cell `c`: column `j` is the pair of the label matrix
`(a, k) ↦ pairT W[j][a] k` and the height of the column. -/
def memberFilling (S c W : PTm n) : PTm n := sequence memberBody (columns S) (pairT S (pairT c W))

ipra_subst memberFilling [subst_sequence, subst_columns, subst_pairT]

theorem member_body_at (S c W j : PTm n) :
    Γ ⊢[PRAAx] inst2 memberBody j (pairT S (pairT c W)) ≐ memberColumn S c W j := by
  simp only [memberBody, inst2, subst_memberColumn, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) S (pairT c W)
  ipra_congr (memberColumn (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair S (pairT c W), tail.fstE, tail.sndE, .eqRefl j] using [subst_memberColumn]

theorem member_filling_at (S c W j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] entry (memberFilling S c W) j ≐ memberColumn S c W j :=
  (sequence_decode memberBody hj).eqTrans (member_body_at S c W j)

/-- The height of a column of the filling of a word is the height of the cell. -/
theorem member_height_at (S c W j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] sndT (entry (memberFilling S c W) j) ≐ tableRowHeight S c j :=
  (congrSnd (member_filling_at S c W j hj)).eqTrans (snd_pair _ _)

/-- A label of the filling of a word is the pair of the global row and the column ordinal. -/
theorem member_label_at (S c W j a k : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (ha : Γ ⊢[PRAAx] lt a (tableRowHeight S c j)) (hk : Γ ⊢[PRAAx] lt k (tableRowHeight S c j)) :
    Γ ⊢[PRAAx] cell (fstT (entry (memberFilling S c W) j)) a k ≐ pairT (entry (entry W j) a) k :=
  (entry_congr (entry_congr ((congrFst (member_filling_at S c W j hj)).eqTrans (fst_pair _ _)) (.eqRefl a))
    (.eqRefl k)).eqTrans (label_matrix_at _ _ a k ha hk)

/-- The label matrix of a column of the filling of a word pairs every row list that agrees with
the column of the word below `m`, for `m` at most the height. -/
theorem member_paired_rows (S c W R j m : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (hm : Γ ⊢[PRAAx] le m (tableRowHeight S c j)) (same : Γ ⊢[PRAAx] entriesEqual (entry W j) R m) :
    Γ ⊢[PRAAx] pairedPrefix (fstT (entry (memberFilling S c W) j)) R m := by
  show Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
    cell (Syn.shift (Syn.shift (fstT (entry (memberFilling S c W) j)))) (Syn.shift (var 0)) (var 0) ≐
      pairT (entry (Syn.shift (Syn.shift R)) (Syn.shift (var 0))) (var 0)))
  ipra_enter [hr, hk] with [hj, hm, same] using [subst_memberFilling, subst_columns, subst_tableRowHeight,
    subst_entriesEqual, subst_entry, subst_fstT]
  exact (member_label_at _ _ _ _ (var 1) (var 0) hj (lt_of_lt_of_le hr hm) (lt_of_lt_of_le hk hm)).eqTrans
    (congrPairT (entries_at _ _ _ (var 1) same hr) (.eqRefl _))

theorem entries_equal_refl (V m : PTm n) : Γ ⊢[PRAAx] entriesEqual V V m :=
  .allI (.impI (.eqRefl _))

/-- The label matrix of a column of the filling of a word pairs the rows of the column with the
column ordinals. -/
theorem member_paired (S c W j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] pairedPrefix (fstT (entry (memberFilling S c W) j)) (entry W j) (tableRowHeight S c j) :=
  member_paired_rows S c W (entry W j) j _ hj (le_refl _) (entries_equal_refl _ _)

/-! ## The pivot degree -/

/-- The summand program of `columnPivot`. -/
def pivotBody : PTm 2 := pw (fstT (var 1)) (pairT (entry (sndT (var 1)) (var 0)) (var 0))

/-- The Kronecker exponent of the diagonal term of the minor of one column with rows `V` and
height `h`: the sum of `b ^ pairT V[a] a` over `a < h`. -/
def columnPivot (b V h : PTm n) : PTm n := ap2 (sumF pivotBody) h (pairT b V)

ipra_subst columnPivot [subst_ap2, subst_pairT]

theorem pivot_body_at (b V a : PTm n) :
    Γ ⊢[PRAAx] inst2 pivotBody a (pairT b V) ≐ pw b (pairT (entry V a) a) := by
  simp only [pivotBody, inst2, pw, subst_ap2, subst_pairT, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 powF (congrPairT (entry_congr (snd_pair b V) (.eqRefl a)) (.eqRefl a)) (fst_pair b V)

theorem column_pivot_zero (b V : PTm n) : Γ ⊢[PRAAx] columnPivot b V zero ≐ zero :=
  sum_zero _ _

theorem column_pivot_succ (b V h : PTm n) :
    Γ ⊢[PRAAx] columnPivot b V (succ h) ≐ columnPivot b V h + pw b (pairT (entry V h) h) :=
  (sum_succ' pivotBody h (pairT b V)).eqTrans (congrAdd (.eqRefl _) (pivot_body_at b V h))

/-- The column pivot depends only on the rows below the height. -/
theorem column_pivot_congr (b V V' h : PTm n) (same : Γ ⊢[PRAAx] entriesEqual V V' h) :
    Γ ⊢[PRAAx] columnPivot b V h ≐ columnPivot b V' h := by
  unfold columnPivot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] with [same] using [subst_pairT, subst_entriesEqual]
  exact (pivot_body_at _ _ (var 0)).eqTrans
    ((congrAp2 powF (congrPairT (entries_at _ _ _ (var 0) same ha) (.eqRefl _)) (.eqRefl _)).eqTrans
      (pivot_body_at _ _ (var 0)).eqSymm)

/-- The summand program of `pivotPrefix`. -/
def pivotColumnBody : PTm 2 :=
  columnPivot (fstT (sndT (var 1))) (entry (sndT (sndT (sndT (var 1)))) (var 0))
    (tableRowHeight (fstT (var 1)) (fstT (sndT (sndT (var 1)))) (var 0))

/-- The sum of the column pivots of the first `J` columns of the word `W` in the cell `c`. -/
def pivotPrefix (S b c W J : PTm n) : PTm n :=
  ap2 (sumF pivotColumnBody) J (pairT S (pairT b (pairT c W)))

/-- The pivot degree of the word `W` in the cell `c`: the Kronecker exponent of the product of the
diagonal terms of the minors of its columns. -/
def pivotDegree (S b c W : PTm n) : PTm n := pivotPrefix S b c W (columns S)

ipra_subst pivotPrefix [subst_ap2, subst_pairT]
ipra_subst pivotDegree [subst_pivotPrefix, subst_columns]

theorem pivot_column_body_at (S b c W j : PTm n) :
    Γ ⊢[PRAAx] inst2 pivotColumnBody j (pairT S (pairT b (pairT c W))) ≐
      columnPivot b (entry W j) (tableRowHeight S c j) := by
  simp only [pivotColumnBody, inst2, subst_columnPivot, subst_tableRowHeight, subst_entry, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) S (pairT b (pairT c W))
  have rest := tail.sndE
  ipra_congr (columnPivot (var 0) (entry (var 1) (var 4)) (tableRowHeight (var 2) (var 3) (var 4)) : PTm 5)
    with [tail.fstE, rest.sndE, fst_pair S (pairT b (pairT c W)), rest.fstE, .eqRefl j]
    using [subst_columnPivot, subst_tableRowHeight]

theorem pivot_prefix_zero (S b c W : PTm n) : Γ ⊢[PRAAx] pivotPrefix S b c W zero ≐ zero :=
  sum_zero _ _

theorem pivot_prefix_succ (S b c W J : PTm n) :
    Γ ⊢[PRAAx] pivotPrefix S b c W (succ J) ≐
      pivotPrefix S b c W J + columnPivot b (entry W J) (tableRowHeight S c J) :=
  (sum_succ' pivotColumnBody J (pairT S (pairT b (pairT c W)))).eqTrans
    (congrAdd (.eqRefl _) (pivot_column_body_at S b c W J))

/-! ## The label bound and the height total -/

/-- A bound for the labels of the members of the cells with row count `r + 1`. -/
def stageLabelBound (S r : PTm n) : PTm n := succ (pairT r (horizon S))

ipra_subst stageLabelBound [ConciseIPRA.PTm.subst_succ, subst_pairT, subst_horizon]

/-- The summand program of `heightTotal`. -/
def tableHeightBody : PTm 2 := tableRowHeight (fstT (var 1)) (sndT (var 1)) (var 0)

/-- The sum of the heights of the columns of the cell `c`. -/
def heightTotal (S c : PTm n) : PTm n := ap2 (sumF tableHeightBody) (columns S) (pairT S c)

ipra_subst heightTotal [subst_ap2, subst_columns, subst_pairT]

theorem table_height_body_at (S c j : PTm n) :
    Γ ⊢[PRAAx] inst2 tableHeightBody j (pairT S c) ≐ tableRowHeight S c j := by
  simp only [tableHeightBody, inst2, subst_tableRowHeight, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (tableRowHeight (var 0) (var 1) (var 2) : PTm 3) with [fst_pair S c, snd_pair S c, .eqRefl j]
    using [subst_tableRowHeight]

/-- The height total of a cell is the height prefix sum of its profile at the column count. -/
theorem height_total_prefix (S r c : PTm n) :
    Γ ⊢[PRAAx] heightTotal S c ≐ heightPrefix (profile S r c) (columnCount (profile S r c)) := by
  have pointwise : Γ ⊢[PRAAx] heightTotal S c ≐ ap2 (sumF heightBody) (columns S) (profile S r c) := by
    unfold heightTotal
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hj] using [subst_pairT, subst_profile, subst_columns]
    rw [height_body_at]
    exact (table_height_body_at _ _ (var 0)).eqTrans (input_height_at _ _ _ _ _ _).eqSymm
  exact pointwise.eqTrans
    (congrAp2 (sumF heightBody) (input_column_count _ _ _ _ _).eqSymm (.eqRefl (profile S r c)))

/-- The height total of a child cell is at most the height total of its parent. -/
theorem height_total_child (S r c w : PTm n) :
    Γ ⊢[PRAAx] le (heightTotal S (childAddress (profile S r c) w)) (heightTotal S c) := by
  unfold heightTotal
  refine sum_le_params _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT, subst_childAddress, subst_profile, subst_columns]
  exact le_congr (table_height_body_at _ _ (var 0)).eqSymm (table_height_body_at _ _ (var 0)).eqSymm
    (le_congr (table_child_height _ _ _ _ (var 0) hj).eqSymm (input_height_at _ _ _ _ _ _)
      (le_of_eq_add (shorter_height_balance _ _ (var 0)).eqSymm))

/-! ## A member of the next stage and its child -/

/-- The branch of the member `t` of the cell `(r + 1, c)`. -/
def branchIndex (S r c t : PTm n) : PTm n :=
  memberBranch (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t

/-- The position of the child of the member `t` of the cell `(r + 1, c)` in its child cell. -/
def childIndex (S r c t : PTm n) : PTm n :=
  memberChild (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c)) t

/-- The height ordinal of the child cell of the member `t` of the cell `(r + 1, c)`. -/
def childCell (S r c t : PTm n) : PTm n := childAddress (profile S r c) (rawBranchWord S r c t)

/-- The member `t` of the cell `(r + 1, c)`. -/
def memberWord (S r c t : PTm n) : PTm n := entry (familyAt S (succ r) c) t

/-- The member of the cell `(r, childCell S r c t)` that the member `t` of the cell `(r + 1, c)`
borders. -/
def childWord (S r c t : PTm n) : PTm n := entry (familyAt S r (childCell S r c t)) (childIndex S r c t)

ipra_subst branchIndex [subst_memberBranch, subst_profile, subst_restoreRows, subst_childTable,
  subst_familyTable]
ipra_subst childIndex [subst_memberChild, subst_profile, subst_restoreRows, subst_childTable,
  subst_familyTable]
ipra_subst childCell [subst_childAddress, subst_profile, subst_rawBranchWord]
ipra_subst memberWord [subst_entry, subst_familyAt, ConciseIPRA.PTm.subst_succ]
ipra_subst childWord [subst_entry, subst_familyAt, subst_childCell, subst_childIndex]

/-- The branch index, the child index and the child cell of a member are in range. -/
theorem member_child_live (S r c t : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) :
    Γ ⊢[PRAAx] lt (branchIndex S r c t) (interlacingCount (profile S r c)) ⋏
      (lt (childIndex S r c t) (length (familyAt S r (childCell S r c t))) ⋏
        lt (childCell S r c t) (tableSize S)) := by
  have read := family_at_succ_branch_at S r c t hc ht
  exact read.andE₁.andI (read.andE₂.andE₁.andI (child_address_bounded S r c _))

/-- A member is the border of its child. -/
theorem member_word_border (S r c t : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) :
    Γ ⊢[PRAAx] memberWord S r c t ≐
      TerminalBorderingFillings.borderFilling (profile S r c) (rawBranchWord S r c t) (restoreRows S r)
        (childWord S r c t) :=
  (family_at_succ_branch_at S r c t hc ht).andE₂.andE₂

/-- Below the shortened height, a member has the rows of its child. -/
theorem member_child_slot (S r c t j a : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (ha : Γ ⊢[PRAAx] lt a (shorterHeight (profile S r c) (rawBranchWord S r c t) j)) :
    Γ ⊢[PRAAx] entry (entry (memberWord S r c t) j) a ≐ entry (entry (childWord S r c t) j) a := by
  have live := member_child_live S r c t hc ht
  have jp : Γ ⊢[PRAAx] lt j (columnCount (profile S r c)) :=
    lt_congr (.eqRefl _) (input_column_count _ _ _ _ _).eqSymm hj
  have ha' : Γ ⊢[PRAAx] lt a (tableRowHeight S (childCell S r c t) j) :=
    lt_congr (.eqRefl _) (table_child_height S r c (rawBranchWord S r c t) j hj).eqSymm ha
  have old : Γ ⊢[PRAAx] lt (entry (entry (childWord S r c t) j) a) r :=
    table_rows_below_at S r (childCell S r c t) (childIndex S r c t) j a (table_rows_below S r)
      live.andE₂.andE₂ live.andE₂.andE₁ hj ha'
  exact (entry_congr (entry_congr (member_word_border S r c t hc ht) (.eqRefl j)) (.eqRefl a)).eqTrans
    (border_filling_prefix_below (profile S r c) (rawBranchWord S r c t) (restoreRows S r)
      (childWord S r c t) j a r jp ha (restore_rows_at S r j hj) old)

/-- The same statement as a bounded formula: the child column and the member column agree below
the shortened height. -/
theorem member_child_entries (S r c t j : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] entriesEqual (entry (childWord S r c t) j) (entry (memberWord S r c t) j)
      (shorterHeight (profile S r c) (rawBranchWord S r c t) j) := by
  unfold entriesEqual
  ipra_enter [ha] with [hc, ht, hj] using [subst_childWord, subst_memberWord, subst_shorterHeight,
    subst_profile, subst_rawBranchWord, subst_tableSize, subst_familyAt, subst_length, subst_columns,
    ConciseIPRA.PTm.subst_succ, subst_entry]
  exact (member_child_slot _ _ _ _ _ (var 0) hc ht hj ha).eqSymm

/-- Every label of a member of the cell `(r + 1, c)` is below the label bound of the stage. -/
theorem member_label_below (S r c t j a k : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (ha : Γ ⊢[PRAAx] lt a (tableRowHeight S c j)) (hk : Γ ⊢[PRAAx] lt k (tableRowHeight S c j)) :
    Γ ⊢[PRAAx] lt (pairT (entry (entry (memberWord S r c t) j) a) k) (stageLabelBound S r) := by
  have row : Γ ⊢[PRAAx] le (entry (entry (memberWord S r c t) j) a) r :=
    Order.le_of_lt_succ (table_rows_below_at S (succ r) c t j a (table_rows_below S (succ r)) hc ht hj ha)
  have tall : Γ ⊢[PRAAx] le (tableRowHeight S c j) (horizon S) :=
    Order.le_of_lt_succ (bounded_height_at (horizon S) (columns S) _ j (decoded_heights_bounded _ _ c) hj)
  exact Order.lt_succ_of_le (pairT_mono row (le_of_lt (lt_of_lt_of_le hk tall)))

theorem member_labels_below (S r c t j : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] rowLabelsBelow (entry (memberWord S r c t) j) (heightAt (profile S r c) j)
      (stageLabelBound S r) := by
  unfold rowLabelsBelow rowLabelsBelowAt
  ipra_enter [ha, hk] with [hc, ht, hj] using [subst_memberWord, subst_heightAt, subst_profile,
    subst_stageLabelBound, subst_tableSize, subst_familyAt, subst_length, subst_columns,
    ConciseIPRA.PTm.subst_succ, subst_entry]
  exact member_label_below _ _ _ _ _ (var 1) (var 0) hc ht hj
    (lt_congr (.eqRefl _) (input_height_at _ _ _ _ _ _) ha) (lt_congr (.eqRefl _) (input_height_at _ _ _ _ _ _) hk)

/-! ## The border layout -/

/-- Column `j` of the filling of a member and of the filling of its child are in border layout. -/
theorem member_border_column (S r c t j : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] borderColumn (memberFilling S c (memberWord S r c t))
      (memberFilling S (childCell S r c t) (childWord S r c t)) (memberWord S r c t) (profile S r c)
      (rawBranchWord S r c t) r (stageLabelBound S r) j := by
  have heightEq : Γ ⊢[PRAAx] heightAt (profile S r c) j ≐ tableRowHeight S c j := input_height_at _ _ _ _ _ _
  have childEq : Γ ⊢[PRAAx] tableRowHeight S (childCell S r c t) j ≐
      shorterHeight (profile S r c) (rawBranchWord S r c t) j :=
    table_child_height S r c (rawBranchWord S r c t) j hj
  have h1 : Γ ⊢[PRAAx] sndT (entry (memberFilling S c (memberWord S r c t)) j) ≐ heightAt (profile S r c) j :=
    (member_height_at S c _ j hj).eqTrans heightEq.eqSymm
  have h2 : Γ ⊢[PRAAx] pairedPrefix (fstT (entry (memberFilling S c (memberWord S r c t)) j))
      (entry (memberWord S r c t) j) (heightAt (profile S r c) j) :=
    member_paired_rows S c _ _ j _ hj (le_congr (.eqRefl _) heightEq (le_refl _)) (entries_equal_refl _ _)
  have allDistinct : Γ ⊢[PRAAx] distinct (entry (memberWord S r c t) j) (tableRowHeight S c j) :=
    table_rows_distinct_at S (succ r) c t j hc ht hj
  let B : Fm PTm (n+1) := distinct (Syn.shift (entry (memberWord S r c t) j)) (var 0)
  have atRaw : Γ ⊢[PRAAx] B.subst (Syn.inst (tableRowHeight S c j)) := by
    ipra_simpa_inst [B, subst_distinct] using allDistinct
  have h3 : Γ ⊢[PRAAx] distinct (entry (memberWord S r c t) j) (heightAt (profile S r c) j) := by
    ipra_simpa_inst [B, subst_distinct] using Prf.eqSubst1 B heightEq.eqSymm atRaw
  have removedRow := family_at_succ_removed_row S r c t j hc ht hj
  have c1 : Γ ⊢[PRAAx] sndT (entry (memberFilling S (childCell S r c t) (childWord S r c t)) j) ≐
      shorterHeight (profile S r c) (rawBranchWord S r c t) j :=
    (member_height_at S _ _ j hj).eqTrans childEq
  have c2 : Γ ⊢[PRAAx] pairedPrefix (fstT (entry (memberFilling S (childCell S r c t) (childWord S r c t)) j))
      (entry (memberWord S r c t) j) (shorterHeight (profile S r c) (rawBranchWord S r c t) j) :=
    member_paired_rows S _ _ _ j _ hj (le_congr (.eqRefl _) childEq.eqSymm (le_refl _))
      (member_child_entries S r c t j hc ht hj)
  have c3 := member_labels_below S r c t j hc ht hj
  exact (h1.andI (h2.andI (h3.andI removedRow))).andI (c1.andI (c2.andI c3))

/-- The filling of a member of the cell `(r + 1, c)` and the filling of its child are in border
layout for the branch word of the member, the rows of the member and the restored row `r`. -/
theorem member_border_layout (S r c t : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) :
    Γ ⊢[PRAAx] borderLayout (memberFilling S c (memberWord S r c t))
      (memberFilling S (childCell S r c t) (childWord S r c t)) (memberWord S r c t) (profile S r c)
      (rawBranchWord S r c t) r (stageLabelBound S r) := by
  unfold borderLayout
  ipra_enter [hj] with [hc, ht] using [subst_memberFilling, subst_memberWord, subst_childCell, subst_childWord,
    subst_profile, subst_rawBranchWord, subst_stageLabelBound, subst_columnCount, subst_tableSize,
    subst_familyAt, subst_length, ConciseIPRA.PTm.subst_succ]
  exact member_border_column _ _ _ _ (var 0) hc ht (lt_congr (.eqRefl _) (input_column_count _ _ _ _ _) hj)

/-! ## The pivot degree of a member -/

private theorem nat_add_shuffle (a b c d : PTm n) : Γ ⊢[PRAAx] (a + b) + (c + d) ≐ (a + c) + (b + d) := by
  ipra_ring

/-- The column pivot of a member column is the column pivot of the child column plus the top atom
of the column. -/
theorem column_pivot_border (S b r c t j : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] columnPivot b (entry (memberWord S r c t) j) (tableRowHeight S c j) ≐
      columnPivot b (entry (childWord S r c t) j) (tableRowHeight S (childCell S r c t) j) +
        topAtom b (profile S r c) (rawBranchWord S r c t) r j := by
  let p := profile S r c
  let w := rawBranchWord S r c t
  let K := shorterHeight p w j
  have heightEq : Γ ⊢[PRAAx] heightAt p j ≐ tableRowHeight S c j := input_height_at _ _ _ _ _ _
  have childEq : Γ ⊢[PRAAx] tableRowHeight S (childCell S r c t) j ≐ K := table_child_height S r c w j hj
  have balance : Γ ⊢[PRAAx] K + removed p w j ≐ heightAt p j := shorter_height_balance p w j
  have prefixEq : Γ ⊢[PRAAx] columnPivot b (entry (memberWord S r c t) j) K ≐
      columnPivot b (entry (childWord S r c t) j) (tableRowHeight S (childCell S r c t) j) :=
    (column_pivot_congr b _ _ K (member_child_entries S r c t j hc ht hj)).eqSymm.eqTrans
      (congrAp2 (sumF pivotBody) childEq.eqSymm (.eqRefl _))
  refine .orE (removed_zero_or_one p w j) ?_ ?_
  · have hK : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] tableRowHeight S c j ≐ K :=
      heightEq.wk.eqSymm.eqTrans (balance.wk.eqSymm.eqTrans ((congrAdd (.eqRefl K) Prf.hyp0).eqTrans (add_zero K)))
    have top0 : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] topAtom b p w r j ≐ zero := mul_eq_zero_of_left Prf.hyp0
    exact (congrAp2 (sumF pivotBody) hK (.eqRefl _)).eqTrans
      (prefixEq.wk.eqTrans ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) top0.eqSymm)))
  · have hK : (removed p w j ≐ one) :: Γ ⊢[PRAAx] tableRowHeight S c j ≐ succ K :=
      heightEq.wk.eqSymm.eqTrans (balance.wk.eqSymm.eqTrans
        ((congrAdd (.eqRefl K) Prf.hyp0).eqTrans (succ_eq_add_one K).eqSymm))
    have last : (removed p w j ≐ one) :: Γ ⊢[PRAAx] entry (entry (memberWord S r c t) j) K ≐ r :=
      .impE (family_at_succ_removed_row S r c t j hc ht hj).andE₂.wk Prf.hyp0
    have top1 : (removed p w j ≐ one) :: Γ ⊢[PRAAx] topAtom b p w r j ≐
        pw b (pairT (entry (entry (memberWord S r c t) j) K) K) :=
      (congrMul Prf.hyp0 (congrAp2 powF (congrPairT last.eqSymm (.eqRefl K)) (.eqRefl b))).eqTrans (one_mul _)
    exact (congrAp2 (sumF pivotBody) hK (.eqRefl _)).eqTrans
      ((column_pivot_succ b _ K).eqTrans (congrAdd prefixEq.wk top1.eqSymm))

/-- The pivot prefix of a member is the pivot prefix of its child plus the top prefix of its
branch, at every number of columns up to the column count. -/
theorem pivot_prefix_border (S b r c t J : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) (hJ : Γ ⊢[PRAAx] le J (columns S)) :
    Γ ⊢[PRAAx] pivotPrefix S b c (memberWord S r c t) J ≐
      pivotPrefix S b (childCell S r c t) (childWord S r c t) J +
        topPrefix b (profile S r c) (rawBranchWord S r c t) r J := by
  ipra_qfind_upto J with
    (pivotPrefix (Syn.shift S) (Syn.shift b) (Syn.shift c)
        (memberWord (Syn.shift S) (Syn.shift r) (Syn.shift c) (Syn.shift t)) (var 0) ≐
      pivotPrefix (Syn.shift S) (Syn.shift b) (childCell (Syn.shift S) (Syn.shift r) (Syn.shift c) (Syn.shift t))
          (childWord (Syn.shift S) (Syn.shift r) (Syn.shift c) (Syn.shift t)) (var 0) +
        topPrefix (Syn.shift b) (profile (Syn.shift S) (Syn.shift r) (Syn.shift c))
          (rawBranchWord (Syn.shift S) (Syn.shift r) (Syn.shift c) (Syn.shift t)) (Syn.shift r) (var 0))
    (trivial) [subst_pivotPrefix, subst_topPrefix, subst_memberWord, subst_childCell, subst_childWord,
      subst_profile, subst_rawBranchWord]
  · exact (pivot_prefix_zero _ _ _ _).eqTrans
      (((congrAdd (pivot_prefix_zero _ _ _ _) (top_prefix_zero _ _ _ _)).eqTrans (add_zero zero)).eqSymm)
  · ipra_step [ih, hlt] with [hc, ht, hJ] using [subst_pivotPrefix, subst_topPrefix, subst_memberWord,
      subst_childCell, subst_childWord, subst_profile, subst_rawBranchWord, subst_tableSize, subst_familyAt,
      subst_length, subst_columns, ConciseIPRA.PTm.subst_succ]
    exact (pivot_prefix_succ _ _ _ _ _).eqTrans
      ((congrAdd ih (column_pivot_border _ _ _ _ _ (var 0) hc ht (lt_of_lt_of_le hlt hJ))).eqTrans
        ((nat_add_shuffle _ _ _ _).eqTrans
          (congrAdd (pivot_prefix_succ _ _ _ _ _).eqSymm (top_prefix_succ _ _ _ _ _).eqSymm)))

/-- The pivot degree of a member of the cell `(r + 1, c)` is the pivot degree of its child plus the
top exponent of its branch. -/
theorem pivot_degree_border (S b r c t : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) :
    Γ ⊢[PRAAx] pivotDegree S b c (memberWord S r c t) ≐
      pivotDegree S b (childCell S r c t) (childWord S r c t) +
        topPrefix b (profile S r c) (rawBranchWord S r c t) r (columnCount (profile S r c)) :=
  (pivot_prefix_border S b r c t (columns S) hc ht (le_refl _)).eqTrans
    (congrAdd (.eqRefl _) (congrAp2 (sumF topBody) (input_column_count _ _ _ _ _).eqSymm (.eqRefl _)))

/-! ## The order of the raw list -/

/-- The list of the bordered blocks of the cell `(r + 1, c)`, one block for each branch. -/
private def stageBlocks (S r c : PTm n) : PTm n :=
  borderedBlocks (profile S r c) (restoreRows S r) (childTable (familyTable S r) (profile S r c))

private theorem member_indices (S r c t : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) :
    Γ ⊢[PRAAx] lt (branchIndex S r c t) (length (stageBlocks S r c)) ⋏
      (lt (childIndex S r c t) (length (entry (stageBlocks S r c) (branchIndex S r c t))) ⋏
        (t ≐ flattenedPrefix (stageBlocks S r c) (branchIndex S r c t) + childIndex S r c t)) :=
  flatten_indices (stageBlocks S r c) t (lt_congr (.eqRefl _) (congrFst (family_at_succ S r c hc)) ht)

/-- The branch index is monotone in the member index. -/
theorem member_branch_le (S r c t s : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S (succ r) c))) (hts : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] le (branchIndex S r c t) (branchIndex S r c s) := by
  have idxT := member_indices S r c t hc ht
  have idxS := member_indices S r c s hc hs
  refine .orE (lt_or_le (branchIndex S r c s) (branchIndex S r c t)) ?_ Prf.hyp0
  have pos := flatten_position_lt_of_block_lt (stageBlocks S r c) (branchIndex S r c s) (branchIndex S r c t)
    (childIndex S r c s) (childIndex S r c t) Prf.hyp0 idxS.andE₂.andE₁.wk
  exact lt_irrefl _ _ (lt_of_lt_of_le
    (lt_congr idxS.andE₂.andE₂.wk.eqSymm idxT.andE₂.andE₂.wk.eqSymm pos) hts.wk)

/-- Inside one branch the child index is strictly monotone in the member index. -/
theorem member_child_lt (S r c t s : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (hs : Γ ⊢[PRAAx] lt s (length (familyAt S (succ r) c)))
    (same : Γ ⊢[PRAAx] branchIndex S r c t ≐ branchIndex S r c s) (hts : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] lt (childIndex S r c t) (childIndex S r c s) := by
  have idxT := (member_indices S r c t hc ht).andE₂.andE₂
  have idxS := (member_indices S r c s hc hs).andE₂.andE₂
  have prefixEq : Γ ⊢[PRAAx] flattenedPrefix (stageBlocks S r c) (branchIndex S r c t) ≐
      flattenedPrefix (stageBlocks S r c) (branchIndex S r c s) := by
    ipra_congr (flattenedPrefix (var 0) (var 1) : PTm 2) with [.eqRefl (stageBlocks S r c), same]
      using [subst_flattenedPrefix]
  refine .orE (lt_or_le (childIndex S r c t) (childIndex S r c s)) Prf.hyp0 ?_
  have sle : (le (childIndex S r c s) (childIndex S r c t)) :: Γ ⊢[PRAAx] le s t :=
    le_congr ((congrAdd prefixEq.wk (.eqRefl _)).eqTrans idxS.wk.eqSymm) idxT.wk.eqSymm
      (Common.add_le_add (le_refl (flattenedPrefix (stageBlocks S r c) (branchIndex S r c t))) Prf.hyp0)
  exact lt_irrefl _ _ (lt_of_lt_of_le hts.wk sle)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotMember
