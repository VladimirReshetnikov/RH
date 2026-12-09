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
  have rule : Γ ⊢[PRAAx] lt j m ⟶ distanceBounded (ap3 f (a+j) b u) (ap3 f' (a+j) b u') ε D := by
    simpa only [Fm.subst_imp, subst_lt, subst_distanceBounded, subst_ap3, PTm.subst_add, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h.allE j
  exact .impE rule hj

private def law (f f' : PR 3) (a b u u' m ε D k : PTm n) : Fm PTm n :=
  le k m ⟶ distanceBounded (segment f a b u k) (segment f' a b u' k) (ε*k) D

ipra_subst law

private theorem law_zero (f f' : PR 3) (a b u u' m ε D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] law f f' a b u u' m ε D zero := by
  refine .impI ?_
  have base : Γ ⊢[PRAAx] distanceBounded (qzero : PTm n) qzero (ε*zero) D :=
    GaussianRationalReciprocal.bound_congr (GaussianCoefficientNormOrder.qsub_self (qzero : PTm n)).eqSymm
      (.eqRefl _) (.eqRefl _) (GaussianMonicResidualRadius.zero_bounded (ε*zero) D hD)
  exact (distance_congr (segment_zero f a b u).eqSymm (segment_zero f' a b u').eqSymm (.eqRefl _) (.eqRefl _)
    base).wk

private theorem law_succ (f f' : PR 3) (a b u u' m ε D k : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (node : Γ ⊢[PRAAx] lt k m ⟶ distanceBounded (ap3 f (a+k) b u) (ap3 f' (a+k) b u') ε D)
    (ih : Γ ⊢[PRAAx] law f f' a b u u' m ε D k) : Γ ⊢[PRAAx] law f f' a b u u' m ε D (succ k) := by
  refine .impI ?_
  let Δ := le (succ k) m :: Γ
  have live : Δ ⊢[PRAAx] lt k m := Prf.hyp0
  have before : Δ ⊢[PRAAx] distanceBounded (segment f a b u k) (segment f' a b u' k) (ε*k) D :=
    .impE ih.wk (le_of_lt live)
  have here := Prf.impE node.wk live
  exact distance_congr (segment_succ f a b u k).eqSymm (segment_succ f' a b u' k).eqSymm (by ipra_ring)
    (.eqRefl _) (sum_distance _ _ _ _ _ _ _ hD.wk before here)

/-- Side sums of rows that agree within `ε/D` at the `m` nodes differ by at most `(ε · m)/D`. -/
theorem segment_agreement (f f' : PR 3) (a b u u' m ε D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] nodesAgree f f' a b u u' m ε D) :
    Γ ⊢[PRAAx] distanceBounded (segment f a b u m) (segment f' a b u' m) (ε*m) D := by
  have all : Γ ⊢[PRAAx] .all (law f f' (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift u')
      (Syn.shift m) (Syn.shift ε) (Syn.shift D) (var 0)) := by
    ipra_qfind (⟨trivial, trivial⟩) [subst_law]
    · exact law_zero f f' a b u u' m ε D hD
    · exact law_succ f f' _ _ _ _ _ _ _ _ (Order.shift_one_le hD).wk h.allOpen.wk Prf.hyp0
  have rule : Γ ⊢[PRAAx] law f f' a b u u' m ε D m := by
    simpa only [subst_law, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE m
  exact .impE rule (le_refl m)

/-- Rectangle sums of rows that agree within `ε/D` at every node of the four sides differ by at
most `ε · 2(w + h)/D`. -/
theorem rectangle_agreement (f g f' g' : PR 3) (x y u u' w h ε D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (bottom : Γ ⊢[PRAAx] nodesAgree f f' x y u u' w ε D)
    (top : Γ ⊢[PRAAx] nodesAgree f f' x (y+h) u u' w ε D)
    (right : Γ ⊢[PRAAx] nodesAgree g g' y (x+w) u u' h ε D)
    (left : Γ ⊢[PRAAx] nodesAgree g g' y x u u' h ε D) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u w h) (rectangle f' g' x y u' w h)
      (ε*(two*(w+h))) D := by
  have b := segment_agreement f f' x y u u' w ε D hD bottom
  have t := segment_agreement f f' x (y+h) u u' w ε D hD top
  have r := segment_agreement g g' y (x+w) u u' h ε D hD right
  have l := segment_agreement g g' y x u u' h ε D hD left
  have s₁ := difference_distance _ _ _ _ _ _ _ hD b t
  have s₂ := sum_distance _ _ _ _ _ _ _ hD s₁ r
  have s₃ := difference_distance _ _ _ _ _ _ _ hD s₂ l
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) s₃

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountAgreement
