import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotColumnRaw

/-!
# The digit hypothesis of the product rule for a filling whose columns have rows of one colour

A filling `F` with `D` columns is *coloured* by a table `Rw` of row lists, a list `Rc` of row
colours, a list `κs` of column colours and a row count `q` (`colouredFilling F Rw Rc κs q D`) if for
every column `j < D` the label matrix of the column pairs the row list `Rw[j]` with the column
ordinals on the block of its height, and the rows of `Rw[j]` up to the height are below `q` and
have the colour `κs[j]`. `heightSum F D` is the sum of the heights of the first `D` columns.

Proved, for arbitrary terms in an arbitrary context:

* `column_height_le`, `prefix_height_le`: if `heightSum F D ≤ T`, every column `j < D` has height at
  most `T`, and for `d < D` the heights of the first `d + 1` columns add up to at most `T`;
* `columns_label_range`, `rows_label_range`: the labels of a coloured filling are below
  `labelBound q T k`, for every `k`;
* `fold_splits_of_layout`: for a coloured filling with `heightSum F D ≤ T`, at the radix `succ T`,
  the digit hypothesis `SourceCoefficientReductionSemiFold.foldSplits` of the column-raising
  derivation of every colour `τ` and every column `k`, over the rows below `q`, holds for every
  prefix `d < D`. The statement is unconditional.

The proof of the last statement represents a degree with a nonzero coefficient in the prefix of `d`
columns by the label multiplicities of its trace
(`SourceCoefficientReductionPivotDigits.supported_counts`), and a degree with a nonzero coefficient
in the minor of the column `d` by the label histogram of its word
(`SourceCoefficientReductionPivotColumnRaw.raw_counts`); the total multiplicity is the sum of the
heights of the first `d + 1` columns, so
`SourceCoefficientReductionSemiEuler.digit_split_of_counts` applies.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiFillingSplits

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionPivotColumnRaw (raw_counts)
open SourceCoefficientReductionPivotDigits (supported_counts trace_labels_bound_of_columns)
open SourceCoefficientReductionPivotLayout
  (columnsLabelRange columnLabelRange columnLabelRangeAt rowLabelsBelow rowLabelsBelowAt)
open SourceCoefficientReductionPivotPrefix (columnMinor subst_columnMinor columnDegree subst_columnDegree)
open SourceCoefficientReductionSemiColumn (columnData subst_columnData labelBody label_body_at)
open SourceCoefficientReductionSemiDerivation (familySplits)
open SourceCoefficientReductionSemiEuler (digitSplits digit_split_of_counts)
open SourceCoefficientReductionSemiFold (foldSplits)
open SourceCoefficientReductionSemiLowAddress (labelBound subst_labelBound)
open SourceCoefficientReductionSemiMinor (colourRows subst_colourRows colour_rows_at)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix paired_prefix_at)
open TerminalFillingPolynomialProduct
  (fillingPolynomial subst_fillingPolynomial fillingHorizon subst_fillingHorizon)
open TerminalFillingTraceLabelCounts (traceHeightSum full_trace_height_sum forwardHeightBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "shiftBody" => SourceCoefficientReductionSemiColumn.shiftBody

/-! ## Coloured fillings -/

/-- Column `j` of the filling `F`: its label matrix pairs the row list `Rw[j]` with the column
ordinals, and the rows of `Rw[j]` up to the height are below `q` and have the colour `κs[j]`. -/
def colouredColumn (F Rw Rc κs q j : PTm n) : Fm PTm n :=
  pairedPrefix (fstT (entry F j)) (entry Rw j) (sndT (entry F j)) ⋏
    colourRows (entry Rw j) Rc (entry κs j) (sndT (entry F j)) q

ipra_subst colouredColumn [subst_pairedPrefix, subst_colourRows, subst_entry, subst_fstT, subst_sndT]

/-- Every one of the first `D` columns of the filling `F` is coloured. -/
def colouredFilling (F Rw Rc κs q D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift D) ⟶
    colouredColumn (Syn.shift F) (Syn.shift Rw) (Syn.shift Rc) (Syn.shift κs) (Syn.shift q) (var 0))

ipra_subst colouredFilling [subst_up_shift', subst_lt, subst_colouredColumn]

theorem coloured_column_at (F Rw Rc κs q D j : PTm n) (h : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D)
    (hj : Γ ⊢[PRAAx] lt j D) : Γ ⊢[PRAAx] colouredColumn F Rw Rc κs q j := by
  ipra_elim h at j with [hj] using [colouredFilling, subst_colouredColumn]

/-! ## Heights -/

/-- The sum of the heights of the first `d` columns of the filling `F`. -/
def heightSum (F d : PTm n) : PTm n := ap2 (sumF forwardHeightBody) d F

ipra_subst heightSum [subst_ap2]

private theorem forward_height_at (F j : PTm n) : inst2 forwardHeightBody j F = sndT (entry F j) := by
  simp only [forwardHeightBody, inst2, subst_sndT, subst_entry, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]

private theorem sum_prefix_le (g : PTm 2) (M K x : PTm n) (h : Γ ⊢[PRAAx] le M K) :
    Γ ⊢[PRAAx] le (ap2 (sumF g) M x) (ap2 (sumF g) K x) :=
  le_congr (.eqRefl _)
    ((congrAp2 (sumF g) (eq_add_of_le h) (.eqRefl x)).eqTrans (sum_split g M (monus K M) x)).eqSymm
    (le_add_right _ _)

/-- A column of a filling whose heights add up to at most `T` has height at most `T`. -/
theorem column_height_le (F D T j : PTm n) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hj : Γ ⊢[PRAAx] lt j D) : Γ ⊢[PRAAx] le (sndT (entry F j)) T := by
  have term := term_le_sum forwardHeightBody (x := F) hj
  rw [forward_height_at] at term
  exact le_trans term heights

/-- For `d < D` the heights of the first `d + 1` columns add up to at most the bound on all
heights. -/
theorem prefix_height_le (F D T d : PTm n) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hd : Γ ⊢[PRAAx] lt d D) : Γ ⊢[PRAAx] le (traceHeightSum F d d + sndT (entry F d)) T := by
  have step := sum_succ' (Γ := Γ) forwardHeightBody d F
  rw [forward_height_at] at step
  exact le_trans
    (le_congr ((congrAdd (full_trace_height_sum F d) (.eqRefl _)).eqTrans step.eqSymm).eqSymm (.eqRefl _)
      (sum_prefix_le forwardHeightBody (succ d) D F hd)) heights

/-! ## Label bounds -/

private theorem row_label_below (F Rw Rc κs q D T k j a i : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hj : Γ ⊢[PRAAx] lt j D) (ha : Γ ⊢[PRAAx] lt a (sndT (entry F j)))
    (hi : Γ ⊢[PRAAx] lt i (sndT (entry F j))) :
    Γ ⊢[PRAAx] lt (pairT (entry (entry Rw j) a) i) (labelBound q T k) := by
  have col := coloured_column_at F Rw Rc κs q D j layout hj
  have row := (colour_rows_at (entry Rw j) Rc (entry κs j) (sndT (entry F j)) q a col.andE₂ ha).andE₁
  exact Order.lt_succ_of_le (pairT_mono (le_of_lt row)
    (le_trans (le_of_lt hi) (le_trans (column_height_le F D T j heights hj) (le_add_right T (succ k)))))

private theorem cell_label_below (F Rw Rc κs q D T k j a i : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hj : Γ ⊢[PRAAx] lt j D) (ha : Γ ⊢[PRAAx] lt a (sndT (entry F j)))
    (hi : Γ ⊢[PRAAx] lt i (sndT (entry F j))) :
    Γ ⊢[PRAAx] lt (cell (fstT (entry F j)) a i) (labelBound q T k) :=
  lt_congr (paired_prefix_at _ _ _ a i (coloured_column_at F Rw Rc κs q D j layout hj).andE₁ ha hi).eqSymm
    (.eqRefl _) (row_label_below F Rw Rc κs q D T k j a i layout heights hj ha hi)

/-- The cells of the label matrices of the first `d ≤ D` columns of a coloured filling are below the
label bound. -/
theorem columns_label_range (F Rw Rc κs q D T k d : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hd : Γ ⊢[PRAAx] le d D) : Γ ⊢[PRAAx] columnsLabelRange F d (labelBound q T k) := by
  unfold columnsLabelRange columnLabelRange columnLabelRangeAt
  ipra_enter [hj, ha, hi] with [layout, heights, hd] using [subst_colouredFilling, subst_heightSum, subst_le,
    subst_labelBound, subst_entry, subst_sndT, subst_fstT, subst_cell]
  exact cell_label_below _ _ _ _ _ _ _ _ (var 2) (var 1) (var 0) layout heights (lt_of_lt_of_le hj hd) ha hi

/-- The labels of the rows of a column of a coloured filling are below the label bound. -/
theorem rows_label_range (F Rw Rc κs q D T k j : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] rowLabelsBelow (entry Rw j) (sndT (entry F j)) (labelBound q T k) := by
  unfold rowLabelsBelow rowLabelsBelowAt
  ipra_enter [ha, hi] with [layout, heights, hj] using [subst_colouredFilling, subst_heightSum, subst_le,
    subst_lt, subst_labelBound, subst_entry, subst_sndT, subst_pairT]
  exact row_label_below _ _ _ _ _ _ _ _ _ (var 1) (var 0) layout heights hj ha hi

/-! ## One split -/

private theorem dg_label_congr (b x : PTm n) {l l' : PTm n} (h : Γ ⊢[PRAAx] l ≐ l') :
    Γ ⊢[PRAAx] dg b l x ≐ dg b l' x :=
  congrAp2 remF (congrAp2 quoF (.eqRefl x) (congrPw (.eqRefl b) h)) (.eqRefl b)

/-- At a split `i` of a degree `x` with a nonzero coefficient of the prefix of `d` columns at `i`
and a nonzero coefficient of the minor of the column `d` at `x - i`, the digit of `x` at the label
`pairT a (k + 1)`, `a < q`, is the sum of the digits of the two parts. -/
private theorem split_digit (F Rw Rc κs q D T k d a x i : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hd : Γ ⊢[PRAAx] lt d D) (ha : Γ ⊢[PRAAx] lt a q) (hi : Γ ⊢[PRAAx] lt i (succ x))
    (hP : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) i ≐
      qzero))
    (hQ : Γ ⊢[PRAAx] neg (exponentCoefficient (columnMinor (entry F d) (succ T))
      (columnDegree (entry F d) (succ T)) (monus x i) ≐ qzero)) :
    Γ ⊢[PRAAx] dg (succ T) (pairT a (succ k)) x ≐
      dg (succ T) (pairT a (succ k)) i + dg (succ T) (pairT a (succ k)) (monus x i) := by
  have col := coloured_column_at F Rw Rc κs q D d layout hd
  have range := trace_labels_bound_of_columns F (succ T) d i (labelBound q T k)
    (columns_label_range F Rw Rc κs q D T k d layout heights (le_of_lt hd))
  have rep₁ := supported_counts F d i (labelBound q T k) T hP range
  have rep₂ := raw_counts (fstT (entry F d)) (entry Rw d) (sndT (entry F d)) T (labelBound q T k) (monus x i)
    col.andE₁ (rows_label_range F Rw Rc κs q D T k d layout heights hd) hQ
  have total := le_congr (congrAdd rep₁.andE₂ rep₂.andE₂).eqSymm (.eqRefl T)
    (prefix_height_le F D T d heights hd)
  exact digit_split_of_counts _ _ T (labelBound q T k) (pairT a (succ k)) x i (Order.le_of_lt_succ hi)
    rep₁.andE₁ rep₂.andE₁ total
    (Order.lt_succ_of_le (pairT_mono (le_of_lt ha) (le_add_left (succ k) T)))

private theorem split_digit_label (F Rw Rc κs q D T τ k d a x i : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hd : Γ ⊢[PRAAx] lt d D) (ha : Γ ⊢[PRAAx] lt a q) (hi : Γ ⊢[PRAAx] lt i (succ x))
    (hP : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) i ≐
      qzero))
    (hQ : Γ ⊢[PRAAx] neg (exponentCoefficient (columnMinor (entry F d) (succ T))
      (columnDegree (entry F d) (succ T)) (monus x i) ≐ qzero)) :
    Γ ⊢[PRAAx] dg (succ T) (inst2 labelBody a (columnData (succ T) Rc τ k)) x ≐
      dg (succ T) (inst2 labelBody a (columnData (succ T) Rc τ k)) i +
        dg (succ T) (inst2 labelBody a (columnData (succ T) Rc τ k)) (monus x i) := by
  have label := label_body_at (Γ := Γ) (succ T) Rc τ k a
  exact (dg_label_congr _ _ label).eqTrans
    ((split_digit F Rw Rc κs q D T k d a x i layout heights hd ha hi hP hQ).eqTrans
      (congrAdd (dg_label_congr _ _ label).eqSymm (dg_label_congr _ _ label).eqSymm))

/-! ## The digit hypothesis -/

/-- The digit hypothesis of the product rule for one row `a < q` at a degree `x`. -/
theorem digit_splits_of_layout (F Rw Rc κs q D T τ k d a x : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hd : Γ ⊢[PRAAx] lt d D) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] digitSplits (fillingPolynomial F (succ T) d) (columnMinor (entry F d) (succ T))
      (fillingHorizon F (succ T) d) (columnDegree (entry F d) (succ T)) (succ T)
      (inst2 labelBody a (columnData (succ T) Rc τ k)) x := by
  unfold digitSplits
  ipra_enter [hi, hP, hQ] with [layout, heights, hd, ha] using [subst_colouredFilling, subst_heightSum, subst_le,
    subst_lt, subst_neg, subst_exponentCoefficient, subst_qzero, subst_fillingPolynomial, subst_fillingHorizon,
    subst_columnMinor, subst_columnDegree, subst_columnData, subst_entry, ConciseIPRA.PTm.subst_succ,
    PTm.subst_monus, PTm.subst_add]
  exact split_digit_label _ _ _ _ _ _ _ _ _ _ _ _ (var 0) layout heights hd ha hi hP hQ

/-- The digit hypothesis of the product rule for every row below `q` at a degree `e`. -/
theorem family_splits_of_layout (F Rw Rc κs q D T τ k d e : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hd : Γ ⊢[PRAAx] lt d D) :
    Γ ⊢[PRAAx] familySplits labelBody shiftBody (fillingPolynomial F (succ T) d)
      (columnMinor (entry F d) (succ T)) (fillingHorizon F (succ T) d) (columnDegree (entry F d) (succ T))
      (succ T) (columnData (succ T) Rc τ k) q e := by
  unfold familySplits
  ipra_enter [ha] with [layout, heights, hd] using [subst_colouredFilling, subst_heightSum, subst_le, subst_lt,
    subst_fillingPolynomial, subst_fillingHorizon, subst_columnMinor, subst_columnDegree, subst_columnData,
    subst_entry, ConciseIPRA.PTm.subst_succ]
  exact digit_splits_of_layout _ _ _ _ _ _ _ _ _ _ (var 0) _ layout heights hd ha

/-- For a coloured filling whose heights add up to at most `T`, at the radix `succ T`: the digit
hypothesis of the product rule for the column-raising derivation of the colour `τ` and the column
`k`, over the rows below `q`, holds for the prefix of `d < D` columns and the minor of the column
`d`, at every degree up to the horizon of the prefix of `d + 1` columns. -/
theorem fold_splits_of_layout (F Rw Rc κs q D T τ k d : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hd : Γ ⊢[PRAAx] lt d D) :
    Γ ⊢[PRAAx] foldSplits labelBody shiftBody F (succ T) d (columnData (succ T) Rc τ k) q := by
  unfold foldSplits
  ipra_enter [he] with [layout, heights, hd] using [subst_colouredFilling, subst_heightSum, subst_le, subst_lt,
    subst_fillingPolynomial, subst_fillingHorizon, subst_columnMinor, subst_columnDegree, subst_columnData,
    subst_entry, ConciseIPRA.PTm.subst_succ]
  exact family_splits_of_layout _ _ _ _ _ _ _ _ _ _ (var 0) layout heights hd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiFillingSplits
