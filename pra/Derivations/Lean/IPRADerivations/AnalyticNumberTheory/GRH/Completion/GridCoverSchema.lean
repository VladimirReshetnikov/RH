import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacterMargin
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder

/-!
# The margin schema over a two-dimensional grid of mesh points

Grid of the denominator `S` in the chart of level `J`: the vertices
`centeredVertex J S 0 i j` (`i/S + (j/S)·√−1`, `VerticalSegmentMesh.vertPoint` with the foot `i`)
and their mirror images `mirrorVertex J S i j` (`i/S − (j/S)·√−1`,
`VerticalSegmentMesh.mirrorPoint`). `P` is a table (a term of the outer context), `m/D` a margin
whose two terms belong to the outer context, hence do not depend on the indices.

## The schemas (object-level formulas; each binder is bounded)

* `columnLower P J S Nj m D i`: for every `j ≤ Nj`, `|P(centeredVertex J S 0 i j)| ≥ m/D`
  (`lower (evaluate P …) m D`). This is the conclusion of `VerticalSegmentCut.real_vertical_margin`
  for ONE foot `i`, quantified over the mesh index;
* `gridLower P J S lo hi Nj m D`: for every `i` with `lo ≤ i ≤ hi`, `columnLower P J S Nj m D i`;
* `columnLowerMirror`, `gridLowerMirror`: the same with `mirrorVertex J S i j`;
* `gridMargin q J κ kp S lo hi Nj m D = gridLower (characterTable q J κ kp) J S lo hi Nj m D` and
  `gridMarginMirror`: the two hypotheses of `GridCoverCut.root_cover_of_grid`, for the product
  table of the characters modulo `q` at the stages `κ` (nonprincipal) and `kp` (principal).

## Results (arbitrary terms, arbitrary context; quantifier manipulation only)

* `column_at`, `grid_at`, `grid_margin_at` (and the mirror versions): the schemas at given indices;
* `column_of_rows`, `grid_of_columns` (and mirror): the schemas from derivations under the binders;
* `column_congr`, `column_mirror_congr`: the schemas respect derived equalities of their terms;
* `column_weaken`, `grid_weaken` (and mirror): a smaller margin `m′/D′ ≤ m/D`;
* `grid_restrict` (and mirror): fewer columns;
* `grid_join` (and mirror): the columns `lo..mid` and `mid+1..hi` with the same margin give the
  columns `lo..hi` (for a grid assembled from regions with margins of different origin; first
  bring the two margins to a common one by `grid_weaken`);
* `shift_grid`, `shift_grid_mirror`: the schemas under one new variable.

Not proved here: no margin is derived. How `columnLower` is the conclusion of
`real_vertical_margin` is `GridCoverVertical.real_vertical_column` (`real_mirror_column` below the
axis).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GridCoverSchema

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (subst_centeredVertex)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerOrder (lower_mono)
open QuadraticRightBoxGrid (centeredVertex)
open MarginFamilyCharacterMargin (characterTable)
open VerticalSegmentVertex (mirrorVertex subst_mirrorVertex)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst characterTable

/-- The value of a table respects a derived equality of the points. -/
theorem evaluate_point_congr {P z z' : PTm n} (h : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] evaluate P z ≐ evaluate P z' := by
  ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [.eqRefl P, h]

/-! ### The schemas -/

/-- **The margin on one column above the axis**: `|P(centeredVertex J S 0 i j)| ≥ m/D` for every
`j ≤ Nj`. -/
def columnLower (P J S Nj m D i : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift Nj) ⟶
    lower (evaluate (Syn.shift P)
      (centeredVertex (Syn.shift J) (Syn.shift S) zero (Syn.shift i) (var 0)))
      (Syn.shift m) (Syn.shift D))
ipra_subst columnLower [Syn.subst_shift, Syn.shift_subst, subst_centeredVertex]

/-- **The margin on one column below the axis**: `|P(mirrorVertex J S i j)| ≥ m/D` for every
`j ≤ Nj`. -/
def columnLowerMirror (P J S Nj m D i : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift Nj) ⟶
    lower (evaluate (Syn.shift P)
      (mirrorVertex (Syn.shift J) (Syn.shift S) (Syn.shift i) (var 0)))
      (Syn.shift m) (Syn.shift D))
ipra_subst columnLowerMirror [Syn.subst_shift, Syn.shift_subst, subst_mirrorVertex]

/-- **The margin on the grid above the axis**: `columnLower` on every column `lo ≤ i ≤ hi`. -/
def gridLower (P J S lo hi Nj m D : PTm n) : Fm PTm n :=
  .all (le (Syn.shift lo) (var 0) ⟶ le (var 0) (Syn.shift hi) ⟶
    columnLower (Syn.shift P) (Syn.shift J) (Syn.shift S) (Syn.shift Nj) (Syn.shift m)
      (Syn.shift D) (var 0))
ipra_subst gridLower [Syn.subst_shift, Syn.shift_subst]

/-- **The margin on the grid below the axis.** -/
def gridLowerMirror (P J S lo hi Nj m D : PTm n) : Fm PTm n :=
  .all (le (Syn.shift lo) (var 0) ⟶ le (var 0) (Syn.shift hi) ⟶
    columnLowerMirror (Syn.shift P) (Syn.shift J) (Syn.shift S) (Syn.shift Nj) (Syn.shift m)
      (Syn.shift D) (var 0))
ipra_subst gridLowerMirror [Syn.subst_shift, Syn.shift_subst]

/-- **The margin of the product of the character tables on the grid above the axis.** -/
def gridMargin (q J κ kp S lo hi Nj m D : PTm n) : Fm PTm n :=
  gridLower (characterTable q J κ kp) J S lo hi Nj m D
ipra_subst gridMargin

/-- **The margin of the product of the character tables on the grid below the axis.** -/
def gridMarginMirror (q J κ kp S lo hi Nj m D : PTm n) : Fm PTm n :=
  gridLowerMirror (characterTable q J κ kp) J S lo hi Nj m D
ipra_subst gridMarginMirror

/-! ### Elimination and introduction -/

theorem column_at {P J S Nj m D i j : PTm n} (H : Γ ⊢[PRAAx] columnLower P J S Nj m D i)
    (hj : Γ ⊢[PRAAx] le j Nj) :
    Γ ⊢[PRAAx] lower (evaluate P (centeredVertex J S zero i j)) m D := by
  ipra_elim H at j with [hj] using [columnLower]

theorem column_mirror_at {P J S Nj m D i j : PTm n}
    (H : Γ ⊢[PRAAx] columnLowerMirror P J S Nj m D i) (hj : Γ ⊢[PRAAx] le j Nj) :
    Γ ⊢[PRAAx] lower (evaluate P (mirrorVertex J S i j)) m D := by
  ipra_elim H at j with [hj] using [columnLowerMirror]

theorem grid_at {P J S lo hi Nj m D i : PTm n} (H : Γ ⊢[PRAAx] gridLower P J S lo hi Nj m D)
    (hlo : Γ ⊢[PRAAx] le lo i) (hhi : Γ ⊢[PRAAx] le i hi) :
    Γ ⊢[PRAAx] columnLower P J S Nj m D i := by
  ipra_elim H at i with [hlo, hhi] using [gridLower]

theorem grid_mirror_at {P J S lo hi Nj m D i : PTm n}
    (H : Γ ⊢[PRAAx] gridLowerMirror P J S lo hi Nj m D)
    (hlo : Γ ⊢[PRAAx] le lo i) (hhi : Γ ⊢[PRAAx] le i hi) :
    Γ ⊢[PRAAx] columnLowerMirror P J S Nj m D i := by
  ipra_elim H at i with [hlo, hhi] using [gridLowerMirror]

/-- **The grid margin at one vertex above the axis.** -/
theorem grid_margin_at {q J κ kp S lo hi Nj m D i j : PTm n}
    (H : Γ ⊢[PRAAx] gridMargin q J κ kp S lo hi Nj m D)
    (hlo : Γ ⊢[PRAAx] le lo i) (hhi : Γ ⊢[PRAAx] le i hi) (hj : Γ ⊢[PRAAx] le j Nj) :
    Γ ⊢[PRAAx] lower (evaluate (characterTable q J κ kp) (centeredVertex J S zero i j)) m D :=
  column_at (grid_at H hlo hhi) hj

/-- **The grid margin at one vertex below the axis.** -/
theorem grid_margin_mirror_at {q J κ kp S lo hi Nj m D i j : PTm n}
    (H : Γ ⊢[PRAAx] gridMarginMirror q J κ kp S lo hi Nj m D)
    (hlo : Γ ⊢[PRAAx] le lo i) (hhi : Γ ⊢[PRAAx] le i hi) (hj : Γ ⊢[PRAAx] le j Nj) :
    Γ ⊢[PRAAx] lower (evaluate (characterTable q J κ kp) (mirrorVertex J S i j)) m D :=
  column_mirror_at (grid_mirror_at H hlo hhi) hj

/-- A column from a derivation under the binder of the row. -/
theorem column_of_rows {P J S Nj m D i : PTm n}
    (h : le (var 0) (Syn.shift Nj) :: Γ.map Fm.shift ⊢[PRAAx]
      lower (evaluate (Syn.shift P)
        (centeredVertex (Syn.shift J) (Syn.shift S) zero (Syn.shift i) (var 0)))
        (Syn.shift m) (Syn.shift D)) :
    Γ ⊢[PRAAx] columnLower P J S Nj m D i := .allI (.impI h)

theorem column_mirror_of_rows {P J S Nj m D i : PTm n}
    (h : le (var 0) (Syn.shift Nj) :: Γ.map Fm.shift ⊢[PRAAx]
      lower (evaluate (Syn.shift P)
        (mirrorVertex (Syn.shift J) (Syn.shift S) (Syn.shift i) (var 0)))
        (Syn.shift m) (Syn.shift D)) :
    Γ ⊢[PRAAx] columnLowerMirror P J S Nj m D i := .allI (.impI h)

/-- The grid from a derivation of the column under the binder of the column. -/
theorem grid_of_columns {P J S lo hi Nj m D : PTm n}
    (h : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      columnLower (Syn.shift P) (Syn.shift J) (Syn.shift S) (Syn.shift Nj) (Syn.shift m)
        (Syn.shift D) (var 0)) :
    Γ ⊢[PRAAx] gridLower P J S lo hi Nj m D := .allI (.impI (.impI h))

theorem grid_mirror_of_columns {P J S lo hi Nj m D : PTm n}
    (h : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      columnLowerMirror (Syn.shift P) (Syn.shift J) (Syn.shift S) (Syn.shift Nj) (Syn.shift m)
        (Syn.shift D) (var 0)) :
    Γ ⊢[PRAAx] gridLowerMirror P J S lo hi Nj m D := .allI (.impI (.impI h))

/-! ### Shifts and congruence -/

theorem shift_grid {P J S lo hi Nj m D : PTm n} (H : Γ ⊢[PRAAx] gridLower P J S lo hi Nj m D) :
    Γ.map Fm.shift ⊢[PRAAx] gridLower (Syn.shift P) (Syn.shift J) (Syn.shift S) (Syn.shift lo)
      (Syn.shift hi) (Syn.shift Nj) (Syn.shift m) (Syn.shift D) := by
  simpa only [Fm.shift, subst_gridLower, Syn.shift] using H.shift

theorem shift_grid_mirror {P J S lo hi Nj m D : PTm n}
    (H : Γ ⊢[PRAAx] gridLowerMirror P J S lo hi Nj m D) :
    Γ.map Fm.shift ⊢[PRAAx] gridLowerMirror (Syn.shift P) (Syn.shift J) (Syn.shift S)
      (Syn.shift lo) (Syn.shift hi) (Syn.shift Nj) (Syn.shift m) (Syn.shift D) := by
  simpa only [Fm.shift, subst_gridLowerMirror, Syn.shift] using H.shift

theorem column_congr {P P' J J' S S' Nj Nj' m m' D D' i i' : PTm n}
    (eP : Γ ⊢[PRAAx] P ≐ P') (eJ : Γ ⊢[PRAAx] J ≐ J') (eS : Γ ⊢[PRAAx] S ≐ S')
    (eN : Γ ⊢[PRAAx] Nj ≐ Nj') (em : Γ ⊢[PRAAx] m ≐ m') (eD : Γ ⊢[PRAAx] D ≐ D')
    (ei : Γ ⊢[PRAAx] i ≐ i') (h : Γ ⊢[PRAAx] columnLower P J S Nj m D i) :
    Γ ⊢[PRAAx] columnLower P' J' S' Nj' m' D' i' := by
  ipra_eqSubsts (columnLower (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : Fm PTm 7)
    with [eP, eJ, eS, eN, em, eD, ei] from h

theorem column_mirror_congr {P P' J J' S S' Nj Nj' m m' D D' i i' : PTm n}
    (eP : Γ ⊢[PRAAx] P ≐ P') (eJ : Γ ⊢[PRAAx] J ≐ J') (eS : Γ ⊢[PRAAx] S ≐ S')
    (eN : Γ ⊢[PRAAx] Nj ≐ Nj') (em : Γ ⊢[PRAAx] m ≐ m') (eD : Γ ⊢[PRAAx] D ≐ D')
    (ei : Γ ⊢[PRAAx] i ≐ i') (h : Γ ⊢[PRAAx] columnLowerMirror P J S Nj m D i) :
    Γ ⊢[PRAAx] columnLowerMirror P' J' S' Nj' m' D' i' := by
  ipra_eqSubsts (columnLowerMirror (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) :
    Fm PTm 7) with [eP, eJ, eS, eN, em, eD, ei] from h

/-! ### A smaller margin, fewer columns, two ranges of columns -/

/-- A column with a smaller margin `m′/D′ ≤ m/D`. -/
theorem column_weaken {P J S Nj m D m' D' i : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (hm : Γ ⊢[PRAAx] le (m'*D) (m*D')) (H : Γ ⊢[PRAAx] columnLower P J S Nj m D i) :
    Γ ⊢[PRAAx] columnLower P J S Nj m' D' i := by
  unfold columnLower; ipra_enter [hj] with [hD, hD', hm, H]
  exact lower_mono _ _ _ _ _ hD hD' hm (column_at H hj)

theorem column_mirror_weaken {P J S Nj m D m' D' i : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (hm : Γ ⊢[PRAAx] le (m'*D) (m*D')) (H : Γ ⊢[PRAAx] columnLowerMirror P J S Nj m D i) :
    Γ ⊢[PRAAx] columnLowerMirror P J S Nj m' D' i := by
  unfold columnLowerMirror; ipra_enter [hj] with [hD, hD', hm, H]
  exact lower_mono _ _ _ _ _ hD hD' hm (column_mirror_at H hj)

/-- **The grid with a smaller margin `m′/D′ ≤ m/D`.** -/
theorem grid_weaken {P J S lo hi Nj m D m' D' : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (hm : Γ ⊢[PRAAx] le (m'*D) (m*D')) (H : Γ ⊢[PRAAx] gridLower P J S lo hi Nj m D) :
    Γ ⊢[PRAAx] gridLower P J S lo hi Nj m' D' := by
  unfold gridLower; ipra_enter [h1, h2] with [hD, hD', hm, H]
  exact column_weaken hD hD' hm (grid_at H h1 h2)

theorem grid_mirror_weaken {P J S lo hi Nj m D m' D' : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (hD' : Γ ⊢[PRAAx] le one D')
    (hm : Γ ⊢[PRAAx] le (m'*D) (m*D')) (H : Γ ⊢[PRAAx] gridLowerMirror P J S lo hi Nj m D) :
    Γ ⊢[PRAAx] gridLowerMirror P J S lo hi Nj m' D' := by
  unfold gridLowerMirror; ipra_enter [h1, h2] with [hD, hD', hm, H]
  exact column_mirror_weaken hD hD' hm (grid_mirror_at H h1 h2)

/-- **Fewer columns.** -/
theorem grid_restrict {P J S lo hi lo' hi' Nj m D : PTm n}
    (hlo : Γ ⊢[PRAAx] le lo lo') (hhi : Γ ⊢[PRAAx] le hi' hi)
    (H : Γ ⊢[PRAAx] gridLower P J S lo hi Nj m D) :
    Γ ⊢[PRAAx] gridLower P J S lo' hi' Nj m D := by
  unfold gridLower; ipra_enter [h1, h2] with [hlo, hhi, H]
  exact grid_at H (le_trans hlo h1) (le_trans h2 hhi)

theorem grid_mirror_restrict {P J S lo hi lo' hi' Nj m D : PTm n}
    (hlo : Γ ⊢[PRAAx] le lo lo') (hhi : Γ ⊢[PRAAx] le hi' hi)
    (H : Γ ⊢[PRAAx] gridLowerMirror P J S lo hi Nj m D) :
    Γ ⊢[PRAAx] gridLowerMirror P J S lo' hi' Nj m D := by
  unfold gridLowerMirror; ipra_enter [h1, h2] with [hlo, hhi, H]
  exact grid_mirror_at H (le_trans hlo h1) (le_trans h2 hhi)

/-- A column of the union of two ranges of columns. -/
theorem column_of_parts {P J S lo mid hi Nj m D i : PTm n}
    (H₁ : Γ ⊢[PRAAx] gridLower P J S lo mid Nj m D)
    (H₂ : Γ ⊢[PRAAx] gridLower P J S (succ mid) hi Nj m D)
    (h1 : Γ ⊢[PRAAx] le lo i) (h2 : Γ ⊢[PRAAx] le i hi) :
    Γ ⊢[PRAAx] columnLower P J S Nj m D i :=
  (lt_or_le mid i).orE
    (grid_at H₂.wk (Prf.hyp0 : (lt mid i :: Γ) ⊢[PRAAx] le (succ mid) i) h2.wk)
    (grid_at H₁.wk h1.wk Prf.hyp0)

theorem column_mirror_of_parts {P J S lo mid hi Nj m D i : PTm n}
    (H₁ : Γ ⊢[PRAAx] gridLowerMirror P J S lo mid Nj m D)
    (H₂ : Γ ⊢[PRAAx] gridLowerMirror P J S (succ mid) hi Nj m D)
    (h1 : Γ ⊢[PRAAx] le lo i) (h2 : Γ ⊢[PRAAx] le i hi) :
    Γ ⊢[PRAAx] columnLowerMirror P J S Nj m D i :=
  (lt_or_le mid i).orE
    (grid_mirror_at H₂.wk (Prf.hyp0 : (lt mid i :: Γ) ⊢[PRAAx] le (succ mid) i) h2.wk)
    (grid_mirror_at H₁.wk h1.wk Prf.hyp0)

/-- **The columns `lo..mid` and `mid+1..hi` give the columns `lo..hi`.** -/
theorem grid_join {P J S lo mid hi Nj m D : PTm n}
    (H₁ : Γ ⊢[PRAAx] gridLower P J S lo mid Nj m D)
    (H₂ : Γ ⊢[PRAAx] gridLower P J S (succ mid) hi Nj m D) :
    Γ ⊢[PRAAx] gridLower P J S lo hi Nj m D := by
  unfold gridLower; ipra_enter [h1, h2] with [H₁, H₂]
  exact column_of_parts H₁ H₂ h1 h2

theorem grid_mirror_join {P J S lo mid hi Nj m D : PTm n}
    (H₁ : Γ ⊢[PRAAx] gridLowerMirror P J S lo mid Nj m D)
    (H₂ : Γ ⊢[PRAAx] gridLowerMirror P J S (succ mid) hi Nj m D) :
    Γ ⊢[PRAAx] gridLowerMirror P J S lo hi Nj m D := by
  unfold gridLowerMirror; ipra_enter [h1, h2] with [H₁, H₂]
  exact column_mirror_of_parts H₁ H₂ h1 h2

#print axioms grid_margin_at
#print axioms grid_margin_mirror_at
#print axioms column_of_rows
#print axioms grid_of_columns
#print axioms shift_grid
#print axioms shift_grid_mirror
#print axioms column_congr
#print axioms column_mirror_congr
#print axioms grid_weaken
#print axioms grid_mirror_weaken
#print axioms grid_restrict
#print axioms grid_mirror_restrict
#print axioms grid_join
#print axioms grid_mirror_join

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GridCoverSchema
