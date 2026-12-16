import IPRADerivations.Foundations.RowLabelBounds
import IPRADerivations.Analysis.Polynomials.Determinants.ColumnLabelBounds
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
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalBorderingColumns (columnCount heightAt shorterHeight)
open TerminalBorderingSelectedLabel (pairedPrefix paired_prefix_at)
open TerminalFillingSourceRowProjection (factorLayout)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

ipra_subst borderColumn
ipra_subst borderLayout [subst_up_shift']

theorem border_column_at (A A' R p w u N j : PTm n) (h : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) : Γ ⊢[PRAAx] borderColumn A A' R p w u N j := by
  ipra_elim h at j with [hj] using [borderLayout]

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
  ipra_enter [hj, ha, hk] with [h, hd]
  have col := border_column_at _ _ _ _ _ _ _ (var 2) h (lt_of_lt_of_le hj hd)
  have height := border_parent_height _ _ _ _ _ _ _ _ col
  have ha' := lt_congr (.eqRefl _) height ha; have hk' := lt_congr (.eqRefl _) height hk
  exact lt_congr (paired_prefix_at _ _ _ (var 1) (var 0) (border_parent_paired _ _ _ _ _ _ _ _ col) ha' hk').eqSymm
    (.eqRefl _) (row_labels_below_at _ _ _ (var 1) (var 0) col.andE₂.andE₂.andE₂ ha' hk')

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotLayout
