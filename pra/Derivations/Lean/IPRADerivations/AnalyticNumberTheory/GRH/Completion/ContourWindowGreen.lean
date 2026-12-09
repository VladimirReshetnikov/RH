import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectanglePrimitiveSubdivision
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# A rectangle sum is the sum of its unit cells

`RetainedRectangleSubdivision.rectangle f g x y u w h` is the rectangle sum of two sampled rows
`f` (horizontal sides) and `g` (vertical sides) on the integer mesh rectangle with lower left
corner `(x, y)`, width `w` and height `h`, with datum `u`. The interior sides of a subdivision
cancel exactly (`rectangle_split_width`, `rectangle_split_height`). This module sums bounds for
unit cells, for arbitrary rows `f`, `g` and arbitrary terms in an arbitrary context:

* `rectangle_zero_width`, `rectangle_zero_height`: a degenerate rectangle sum is `0`;
* `row_small`: if every unit cell `(x+i, y)`, `i < W`, has rectangle sum of modulus at most `B/D`
  (`rowCells f g x y u W B D`), then the strip of width `W` and height `1` has rectangle sum of
  modulus at most `W·B/D`;
* `column_small`: if every strip `(x, y+j)`, `j < H`, of width `W` and height `1` has rectangle
  sum of modulus at most `B/D` (`columnCells f g x y u W H B D`), then the rectangle of width `W`
  and height `H` has rectangle sum of modulus at most `H·B/D`.

Not proved here: the bounds for the unit cells are the hypotheses `rowCells`, `columnCells`;
`D ≥ 1` is a hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowGreen

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qzero_canonical)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianReciprocalHorner (qadd_zero_right)
open RetainedRectangleSubdivision (rectangle rectangle_congr segment segmentBody segmentData
  segment_congr rectangle_split_width rectangle_split_height subst_rectangle)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Degenerate rectangles -/

theorem flat_width (R : PTm n) : Γ ⊢[PRAAx] qsub (qadd (qsub qzero qzero) R) R ≐ qzero := by
  ipra_gauss_eq

theorem flat_height (S : PTm n) : Γ ⊢[PRAAx] qsub (qadd (qsub S S) qzero) qzero ≐ qzero := by
  ipra_gauss_eq

theorem rectangle_zero_width (f g : PR 3) (x y u h : PTm n) :
    Γ ⊢[PRAAx] rectangle f g x y u zero h ≐ qzero := by
  have b := GaussianRationalFiniteSum.sum_zero (Γ := Γ) (segmentBody f) (segmentData x y u)
  have t := GaussianRationalFiniteSum.sum_zero (Γ := Γ) (segmentBody f) (segmentData x (y+h) u)
  have r := segment_congr (Γ := Γ) g (.eqRefl y) (add_zero x) (.eqRefl u) (.eqRefl h)
  exact (qsub_congr (qadd_congr (qsub_congr b t) r) (.eqRefl _)).eqTrans (flat_width (segment g y x u h))

theorem rectangle_zero_height (f g : PR 3) (x y u w : PTm n) :
    Γ ⊢[PRAAx] rectangle f g x y u w zero ≐ qzero := by
  have t := segment_congr (Γ := Γ) f (.eqRefl x) (add_zero y) (.eqRefl u) (.eqRefl w)
  have r := GaussianRationalFiniteSum.sum_zero (Γ := Γ) (segmentBody g) (segmentData y (x+w) u)
  have l := GaussianRationalFiniteSum.sum_zero (Γ := Γ) (segmentBody g) (segmentData y x u)
  exact (qsub_congr (qadd_congr (qsub_congr (.eqRefl _) t) r) l).eqTrans (flat_height (segment f x y u w))

/-! ## A strip of unit cells -/

/-- Every unit cell `(x+i, y)`, `i < W`, has rectangle sum of modulus at most `B/D`. -/
def rowCells (f g : PR 3) (x y u W B D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift W) ⟶ distanceBounded
    (rectangle f g (Syn.shift x+var 0) (Syn.shift y) (Syn.shift u) one one) qzero
    (Syn.shift B) (Syn.shift D))

private def rowLaw (f g : PR 3) (x y u W B D k : PTm n) : Fm PTm n :=
  le k W ⟶ distanceBounded (rectangle f g x y u k one) qzero (k*B) D

ipra_subst rowCells [Syn.subst_shift, Syn.shift_subst, subst_rectangle]
ipra_subst rowLaw [subst_rectangle]

theorem row_cell_at (f g : PR 3) (x y u W B D i : PTm n)
    (h : Γ ⊢[PRAAx] rowCells f g x y u W B D) (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g (x+i) y u one one) qzero B D := by
  ipra_elim h at i with [hi] using [rowCells, subst_rectangle]

private theorem row_step (f g : PR 3) (x y u W B D k : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rowCells f g x y u W B D) (hk : Γ ⊢[PRAAx] lt k W)
    (ih : Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u k one) qzero (k*B) D) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u (succ k) one) qzero (succ k*B) D := by
  have split := (rectangle_congr (Γ := Γ) f g (.eqRefl x) (.eqRefl y) (.eqRefl u) (succ_eq_add_one k)
    (.eqRefl one)).eqTrans (rectangle_split_width f g x y u k one one)
  have both := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD ih (row_cell_at f g x y u W B D k h hk)
  exact distance_congr split.eqSymm (qadd_zero_right qzero qzero_canonical) (succ_mul k B).eqSymm
    (.eqRefl _) both

/-- **A strip.** Unit cells of modulus at most `B/D` give a strip of modulus at most `W·B/D`. -/
theorem row_small (f g : PR 3) (x y u W B D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rowCells f g x y u W B D) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u W one) qzero (W*B) D := by
  have ds : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift D) := by simpa [Fm.shift,Syn.shift] using hD.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] rowCells f g (Syn.shift x) (Syn.shift y) (Syn.shift u)
      (Syn.shift W) (Syn.shift B) (Syn.shift D) := by
    simpa [Fm.shift,Syn.shift,subst_rowCells] using h.shift
  have all : Γ ⊢[PRAAx] .all (rowLaw f g (Syn.shift x) (Syn.shift y) (Syn.shift u) (Syn.shift W)
      (Syn.shift B) (Syn.shift D) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_rowLaw]
    · exact .impI (distance_congr (rectangle_zero_width f g x y u one).eqSymm (.eqRefl _)
        (zero_mul B).eqSymm (.eqRefl _)
        (GaussianRationalPowerDifference.distance_refl_zero qzero D hD.wk))
    · refine .impI ?_
      exact row_step f g _ _ _ _ _ _ _ ds.wk.wk hs.wk.wk Prf.hyp0
        (.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0))
  have done : Γ ⊢[PRAAx] rowLaw f g x y u W B D W := by
    simpa only [subst_rowLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE W
  exact .impE done (le_refl _)

/-! ## A stack of strips -/

/-- Every strip `(x, y+j)`, `j < H`, of width `W` and height `1` has rectangle sum of modulus at
most `B/D`. -/
def columnCells (f g : PR 3) (x y u W H B D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift H) ⟶ distanceBounded
    (rectangle f g (Syn.shift x) (Syn.shift y+var 0) (Syn.shift u) (Syn.shift W) one) qzero
    (Syn.shift B) (Syn.shift D))

private def columnLaw (f g : PR 3) (x y u W H B D k : PTm n) : Fm PTm n :=
  le k H ⟶ distanceBounded (rectangle f g x y u W k) qzero (k*B) D

ipra_subst columnCells [Syn.subst_shift, Syn.shift_subst, subst_rectangle]
ipra_subst columnLaw [subst_rectangle]

theorem column_cell_at (f g : PR 3) (x y u W H B D j : PTm n)
    (h : Γ ⊢[PRAAx] columnCells f g x y u W H B D) (hj : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g x (y+j) u W one) qzero B D := by
  ipra_elim h at j with [hj] using [columnCells, subst_rectangle]

private theorem column_step (f g : PR 3) (x y u W H B D k : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] columnCells f g x y u W H B D) (hk : Γ ⊢[PRAAx] lt k H)
    (ih : Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u W k) qzero (k*B) D) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u W (succ k)) qzero (succ k*B) D := by
  have split := (rectangle_congr (Γ := Γ) f g (.eqRefl x) (.eqRefl y) (.eqRefl u) (.eqRefl W)
    (succ_eq_add_one k)).eqTrans (rectangle_split_height f g x y u W k one)
  have both := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD ih
    (column_cell_at f g x y u W H B D k h hk)
  exact distance_congr split.eqSymm (qadd_zero_right qzero qzero_canonical) (succ_mul k B).eqSymm
    (.eqRefl _) both

/-- **A stack.** Strips of modulus at most `B/D` give a rectangle of modulus at most `H·B/D`. -/
theorem column_small (f g : PR 3) (x y u W H B D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] columnCells f g x y u W H B D) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u W H) qzero (H*B) D := by
  have ds : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift D) := by simpa [Fm.shift,Syn.shift] using hD.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] columnCells f g (Syn.shift x) (Syn.shift y) (Syn.shift u)
      (Syn.shift W) (Syn.shift H) (Syn.shift B) (Syn.shift D) := by
    simpa [Fm.shift,Syn.shift,subst_columnCells] using h.shift
  have all : Γ ⊢[PRAAx] .all (columnLaw f g (Syn.shift x) (Syn.shift y) (Syn.shift u) (Syn.shift W)
      (Syn.shift H) (Syn.shift B) (Syn.shift D) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_columnLaw]
    · exact .impI (distance_congr (rectangle_zero_height f g x y u W).eqSymm (.eqRefl _)
        (zero_mul B).eqSymm (.eqRefl _)
        (GaussianRationalPowerDifference.distance_refl_zero qzero D hD.wk))
    · refine .impI ?_
      exact column_step f g _ _ _ _ _ _ _ _ ds.wk.wk hs.wk.wk Prf.hyp0
        (.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0))
  have done : Γ ⊢[PRAAx] columnLaw f g x y u W H B D H := by
    simpa only [subst_columnLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE H
  exact .impE done (le_refl _)

#print axioms row_small
#print axioms column_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowGreen
