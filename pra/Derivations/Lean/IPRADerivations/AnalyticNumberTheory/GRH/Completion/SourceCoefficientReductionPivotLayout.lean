import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceRowProjection

/-!
# The layout of a bordered filling and of the filling it borders

A parent filling `A` and a child filling `A'` over the columns of a profile `p` are in *border
layout* for an interlacing word `w`, a row list table `R`, a restored row `u` and a label bound `N`
(`borderLayout A A' R p w u N`) if for every column `j` of the profile

* the parent column has the height of the profile, its label matrix pairs the rows `R[j]` with the
  column ordinals, the rows are distinct, and the row `u` is absent from a column that the word
  does not shorten and is the last row of a column that it shortens
  (`TerminalFillingSourceRowProjection.factorLayout`);
* the child column has the shortened height, and its label matrix pairs the same rows with the
  column ordinals on the shortened prefix;
* every label `pairT R[j][a] k` with `a, k` below the height is below `N`.

`columnsLabelRange F d N` says that all cells of the label matrices of the first `d` columns of a
filling are below `N`; `border_columns_label_range` derives it for the parent of a border layout.

These are definitions and readbacks only.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotLayout

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalBorderingColumns
  (columnCount subst_columnCount heightAt subst_heightAt shorterHeight subst_shorterHeight)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix paired_prefix_at)
open TerminalFillingSourceRowProjection (factorLayout subst_factorLayout)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Label bounds -/

/-- Row `a` of the row list `V`: every label `pairT V[a] k` with `k < m` is below `N`. -/
def rowLabelsBelowAt (V m N a : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ lt (pairT (entry (Syn.shift V) (Syn.shift a)) (var 0)) (Syn.shift N))

/-- Every label `pairT V[a] k` with `a, k < m` is below `N`. -/
def rowLabelsBelow (V m N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ rowLabelsBelowAt (Syn.shift V) (Syn.shift m) (Syn.shift N) (var 0))

ipra_subst rowLabelsBelowAt [subst_up_shift', subst_lt, subst_pairT, subst_entry]
ipra_subst rowLabelsBelow [subst_up_shift', subst_lt, subst_rowLabelsBelowAt]

theorem row_labels_below_at (V m N a k : PTm n) (h : Γ ⊢[PRAAx] rowLabelsBelow V m N)
    (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k m) : Γ ⊢[PRAAx] lt (pairT (entry V a) k) N := by
  have row : Γ ⊢[PRAAx] rowLabelsBelowAt V m N a := by ipra_elim h at a with [ha] using [rowLabelsBelow]
  ipra_elim row at k with [hk] using [rowLabelsBelowAt]

/-- Row `a` of column `j` of the filling `F`: every cell of the label matrix in the first `sndT F[j]`
columns is below `N`. -/
def columnLabelRangeAt (F N j a : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (sndT (entry F j))) ⟶
    lt (cell (Syn.shift (fstT (entry F j))) (Syn.shift a) (var 0)) (Syn.shift N))

/-- Column `j` of the filling `F`: every cell of the leading square block of its label matrix is
below `N`. -/
def columnLabelRange (F N j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (sndT (entry F j))) ⟶
    columnLabelRangeAt (Syn.shift F) (Syn.shift N) (Syn.shift j) (var 0))

/-- All cells of the label matrices of the first `d` columns of the filling `F` are below `N`. -/
def columnsLabelRange (F d N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ columnLabelRange (Syn.shift F) (Syn.shift N) (var 0))

ipra_subst columnLabelRangeAt [subst_up_shift', subst_lt, subst_cell, subst_entry, subst_fstT, subst_sndT]
ipra_subst columnLabelRange [subst_up_shift', subst_lt, subst_entry, subst_sndT, subst_columnLabelRangeAt]
ipra_subst columnsLabelRange [subst_up_shift', subst_lt, subst_columnLabelRange]

theorem columns_label_range_at (F d N j a k : PTm n) (h : Γ ⊢[PRAAx] columnsLabelRange F d N)
    (hj : Γ ⊢[PRAAx] lt j d) (ha : Γ ⊢[PRAAx] lt a (sndT (entry F j)))
    (hk : Γ ⊢[PRAAx] lt k (sndT (entry F j))) : Γ ⊢[PRAAx] lt (cell (fstT (entry F j)) a k) N := by
  have col : Γ ⊢[PRAAx] columnLabelRange F N j := by ipra_elim h at j with [hj] using [columnsLabelRange]
  have row : Γ ⊢[PRAAx] columnLabelRangeAt F N j a := by ipra_elim col at a with [ha] using [columnLabelRange]
  ipra_elim row at k with [hk] using [columnLabelRangeAt]

/-! ## The border layout -/

/-- Column `j` of a parent filling `A` and of the child filling `A'` that it borders. -/
def borderColumn (A A' R p w u N j : PTm n) : Fm PTm n :=
  factorLayout A R p w u j ⋏
    ((sndT (entry A' j) ≐ shorterHeight p w j) ⋏
      (pairedPrefix (fstT (entry A' j)) (entry R j) (shorterHeight p w j) ⋏
        rowLabelsBelow (entry R j) (heightAt p j) N))

/-- Every column of the profile is in border layout. -/
def borderLayout (A A' R p w u N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (columnCount p)) ⟶
    borderColumn (Syn.shift A) (Syn.shift A') (Syn.shift R) (Syn.shift p) (Syn.shift w) (Syn.shift u)
      (Syn.shift N) (var 0))

ipra_subst borderColumn [subst_factorLayout, subst_entry, subst_sndT, subst_fstT, subst_shorterHeight,
  subst_pairedPrefix, subst_rowLabelsBelow, subst_heightAt]
ipra_subst borderLayout [subst_up_shift', subst_lt, subst_columnCount, subst_borderColumn]

theorem border_column_at (A A' R p w u N j : PTm n) (h : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) : Γ ⊢[PRAAx] borderColumn A A' R p w u N j := by
  ipra_elim h at j with [hj] using [borderLayout, subst_columnCount]

/-- The height of a parent column in border layout is the height of the profile. -/
theorem border_parent_height (A A' R p w u N j : PTm n) (col : Γ ⊢[PRAAx] borderColumn A A' R p w u N j) :
    Γ ⊢[PRAAx] sndT (entry A j) ≐ heightAt p j :=
  col.andE₁.andE₁

/-- The labels of a parent column in border layout pair its rows with the column ordinals. -/
theorem border_parent_paired (A A' R p w u N j : PTm n) (col : Γ ⊢[PRAAx] borderColumn A A' R p w u N j) :
    Γ ⊢[PRAAx] pairedPrefix (fstT (entry A j)) (entry R j) (heightAt p j) :=
  col.andE₁.andE₂.andE₁

/-- All cells of the label matrices of the first `d` parent columns of a border layout are below
the label bound. -/
theorem border_columns_label_range (A A' R p w u N d : PTm n)
    (h : Γ ⊢[PRAAx] borderLayout A A' R p w u N) (hd : Γ ⊢[PRAAx] le d (columnCount p)) :
    Γ ⊢[PRAAx] columnsLabelRange A d N := by
  unfold columnsLabelRange columnLabelRange columnLabelRangeAt
  ipra_enter [hj, ha, hk] with [h, hd] using [subst_borderLayout, subst_columnCount, subst_entry, subst_sndT,
    subst_fstT, subst_cell]
  have col := border_column_at _ _ _ _ _ _ _ (var 2) h (lt_of_lt_of_le hj hd)
  have height := border_parent_height _ _ _ _ _ _ _ _ col
  have ha' := lt_congr (.eqRefl _) height ha
  have hk' := lt_congr (.eqRefl _) height hk
  exact lt_congr (paired_prefix_at _ _ _ (var 1) (var 0) (border_parent_paired _ _ _ _ _ _ _ _ col) ha' hk').eqSymm
    (.eqRefl _) (row_labels_below_at _ _ _ (var 1) (var 0) col.andE₂.andE₂.andE₂ ha' hk')

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotLayout
