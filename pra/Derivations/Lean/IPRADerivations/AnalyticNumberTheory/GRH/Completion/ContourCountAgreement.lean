import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountRows
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference

/-!
# Rows that agree at the nodes have close rectangle sums

Two sampled rows `f`, `f'` with data `u`, `u'` agree within `ε/D` on a side with first index `a`,
fixed coordinate `b` and `m` cells when, for every `j < m`,

  `|ap3 f (a+j) b u − ap3 f' (a+j) b u'| ≤ ε/D`

(`nodesAgree`, one object-level universally quantified formula per side). The samples are the
ones that `RetainedRectangleSubdivision.segment` adds, so they include the mesh weight of the row.

* `segment_agreement`: the two side sums then differ by at most `(ε · m)/D`;
* `rectangle_agreement`: if the four sides of the rectangle with corner `(x, y)`, width `w` and
  height `h` agree within `ε/D`, the two rectangle sums differ by at most `ε · 2(w + h)/D`. Here
  `2(w + h)` is the number of nodes of the contour.

The hypotheses are `1 ≤ D` and the agreement formulas; the module proves no agreement of concrete
rows.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianNameArithmetic (sum_distance)
open GaussianNamedDifference (difference_distance)
open RetainedRectangleSubdivision (segment subst_segment rectangle)
open ContourCountRows (segment_zero segment_succ)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rows `f` (datum `u`) and `f'` (datum `u'`) agree within `ε/D` at the `m` nodes of the side
with first index `a` and fixed coordinate `b`. -/
def nodesAgree (f f' : PR 3) (a b u u' m ε D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    distanceBounded (ap3 f (Syn.shift a+var 0) (Syn.shift b) (Syn.shift u))
      (ap3 f' (Syn.shift a+var 0) (Syn.shift b) (Syn.shift u')) (Syn.shift ε) (Syn.shift D))

/-- The agreement at one node, for a term index. -/
theorem nodes_agree_at (f f' : PR 3) (a b u u' m ε D j : PTm n)
    (h : Γ ⊢[PRAAx] nodesAgree f f' a b u u' m ε D) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] distanceBounded (ap3 f (a+j) b u) (ap3 f' (a+j) b u') ε D := by
  ipra_elim h at j with [hj] using [PTm.subst_add]

private def law (f f' : PR 3) (a b u u' ε D k : PTm n) : Fm PTm n :=
  distanceBounded (segment f a b u k) (segment f' a b u' k) (ε*k) D

ipra_subst law

/-- Side sums of rows that agree within `ε/D` at the `m` nodes differ by at most `(ε · m)/D`. -/
theorem segment_agreement (f f' : PR 3) (a b u u' m ε D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] nodesAgree f f' a b u u' m ε D) :
    Γ ⊢[PRAAx] distanceBounded (segment f a b u m) (segment f' a b u' m) (ε*m) D := by
  ipra_qfind_upto m with (law f f' (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift u')
      (Syn.shift ε) (Syn.shift D) (var 0)) (trivial) [law, subst_law]
  · exact distance_congr (segment_zero f a b u).eqSymm (segment_zero f' a b u').eqSymm (.eqRefl _)
      (.eqRefl _) (GaussianRationalReciprocal.bound_congr
        (GaussianCoefficientNormOrder.qsub_self (qzero : PTm n)).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianMonicResidualRadius.zero_bounded (ε*zero) D hD))
  · exact distance_congr (segment_succ f _ _ _ _).eqSymm (segment_succ f' _ _ _ _).eqSymm (by ipra_ring)
      (.eqRefl _) (sum_distance _ _ _ _ _ _ _ (Order.shift_one_le hD).wk2 Prf.hyp1
        (Prf.impE h.allOpen.wk2 Prf.hyp0))

/-- Rectangle sums of rows that agree within `ε/D` at every node of the four sides differ by at
most `ε · 2(w + h)/D`. -/
theorem rectangle_agreement (f g f' g' : PR 3) (x y u u' w h ε D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (bottom : Γ ⊢[PRAAx] nodesAgree f f' x y u u' w ε D)
    (top : Γ ⊢[PRAAx] nodesAgree f f' x (y+h) u u' w ε D)
    (right : Γ ⊢[PRAAx] nodesAgree g g' y (x+w) u u' h ε D)
    (left : Γ ⊢[PRAAx] nodesAgree g g' y x u u' h ε D) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u w h) (rectangle f' g' x y u' w h)
      (ε*(two*(w+h))) D :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ hD
      (sum_distance _ _ _ _ _ _ _ hD
        (difference_distance _ _ _ _ _ _ _ hD (segment_agreement f f' x y u u' w ε D hD bottom)
          (segment_agreement f f' x (y+h) u u' w ε D hD top))
        (segment_agreement g g' y (x+w) u u' h ε D hD right))
      (segment_agreement g g' y x u u' h ε D hD left))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountAgreement
