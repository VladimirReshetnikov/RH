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
    Γ ⊢[PRAAx] rectangle f g x y u zero h ≐ qzero :=
  (qsub_congr (qadd_congr (qsub_congr (GaussianRationalFiniteSum.sum_zero (segmentBody f) (segmentData x y u))
    (GaussianRationalFiniteSum.sum_zero (segmentBody f) (segmentData x (y+h) u)))
    (segment_congr g (.eqRefl y) (add_zero x) (.eqRefl u) (.eqRefl h))) (.eqRefl _)).eqTrans
    (flat_width (segment g y x u h))

theorem rectangle_zero_height (f g : PR 3) (x y u w : PTm n) :
    Γ ⊢[PRAAx] rectangle f g x y u w zero ≐ qzero :=
  (qsub_congr (qadd_congr (qsub_congr (.eqRefl _) (segment_congr f (.eqRefl x) (add_zero y) (.eqRefl u) (.eqRefl w)))
    (GaussianRationalFiniteSum.sum_zero (segmentBody g) (segmentData y (x+w) u)))
    (GaussianRationalFiniteSum.sum_zero (segmentBody g) (segmentData y x u))).eqTrans
    (flat_height (segment f x y u w))

/-! ## A strip of unit cells -/

/-- Every unit cell `(x+i, y)`, `i < W`, has rectangle sum of modulus at most `B/D`. -/
def rowCells (f g : PR 3) (x y u W B D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift W) ⟶ distanceBounded
    (rectangle f g (Syn.shift x+var 0) (Syn.shift y) (Syn.shift u) one one) qzero
    (Syn.shift B) (Syn.shift D))

private def rowLaw (f g : PR 3) (x y u B D k : PTm n) : Fm PTm n :=
  distanceBounded (rectangle f g x y u k one) qzero (k*B) D

ipra_subst rowCells [Syn.subst_shift, Syn.shift_subst, subst_rectangle]
ipra_subst rowLaw [subst_rectangle]

theorem row_cell_at (f g : PR 3) (x y u W B D i : PTm n)
    (h : Γ ⊢[PRAAx] rowCells f g x y u W B D) (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g (x+i) y u one one) qzero B D := by
  ipra_elim h at i with [hi] using [rowCells, subst_rectangle]

/-- **A strip.** Unit cells of modulus at most `B/D` give a strip of modulus at most `W·B/D`. -/
theorem row_small (f g : PR 3) (x y u W B D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rowCells f g x y u W B D) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u W one) qzero (W*B) D := by
  ipra_qfind_upto W with (rowLaw f g (Syn.shift x) (Syn.shift y) (Syn.shift u)
      (Syn.shift B) (Syn.shift D) (var 0)) (trivial) [rowLaw, subst_rowLaw]
  · exact distance_congr (rectangle_zero_width f g x y u one).eqSymm (.eqRefl _)
      (zero_mul B).eqSymm (.eqRefl _) (GaussianRationalPowerDifference.distance_refl_zero qzero D hD)
  · exact distance_congr ((rectangle_congr f g (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (succ_eq_add_one _) (.eqRefl one)).eqTrans
        (rectangle_split_width f g _ _ _ _ one one)).eqSymm
      (qadd_zero_right qzero qzero_canonical) (succ_mul _ _).eqSymm (.eqRefl _)
      (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ (Order.shift_one_le hD).wk2 Prf.hyp1
        (Prf.impE h.allOpen.wk2 Prf.hyp0))

/-! ## A stack of strips -/

/-- Every strip `(x, y+j)`, `j < H`, of width `W` and height `1` has rectangle sum of modulus at
most `B/D`. -/
def columnCells (f g : PR 3) (x y u W H B D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift H) ⟶ distanceBounded
    (rectangle f g (Syn.shift x) (Syn.shift y+var 0) (Syn.shift u) (Syn.shift W) one) qzero
    (Syn.shift B) (Syn.shift D))

private def columnLaw (f g : PR 3) (x y u W B D k : PTm n) : Fm PTm n :=
  distanceBounded (rectangle f g x y u W k) qzero (k*B) D

ipra_subst columnCells [Syn.subst_shift, Syn.shift_subst, subst_rectangle]
ipra_subst columnLaw [subst_rectangle]

theorem column_cell_at (f g : PR 3) (x y u W H B D j : PTm n)
    (h : Γ ⊢[PRAAx] columnCells f g x y u W H B D) (hj : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g x (y+j) u W one) qzero B D := by
  ipra_elim h at j with [hj] using [columnCells, subst_rectangle]

/-- **A stack.** Strips of modulus at most `B/D` give a rectangle of modulus at most `H·B/D`. -/
theorem column_small (f g : PR 3) (x y u W H B D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] columnCells f g x y u W H B D) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u W H) qzero (H*B) D := by
  ipra_qfind_upto H with (columnLaw f g (Syn.shift x) (Syn.shift y) (Syn.shift u)
      (Syn.shift W) (Syn.shift B) (Syn.shift D) (var 0)) (trivial) [columnLaw, subst_columnLaw]
  · exact distance_congr (rectangle_zero_height f g x y u W).eqSymm (.eqRefl _)
      (zero_mul B).eqSymm (.eqRefl _) (GaussianRationalPowerDifference.distance_refl_zero qzero D hD)
  · exact distance_congr ((rectangle_congr f g (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (succ_eq_add_one _)).eqTrans (rectangle_split_height f g _ _ _ _ _ one)).eqSymm
      (qadd_zero_right qzero qzero_canonical) (succ_mul _ _).eqSymm (.eqRefl _)
      (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ (Order.shift_one_le hD).wk2 Prf.hyp1
        (Prf.impE h.allOpen.wk2 Prf.hyp0))

#print axioms row_small
#print axioms column_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowGreen
