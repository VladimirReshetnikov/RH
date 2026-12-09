import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourWindowTaylor
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale

/-!
# The rows of a coefficient table on a parallelogram mesh

A mesh is given by a base point `c` and two steps `p`, `q` (Gaussian rationals); its nodes are

    node c p q a b = c + a·p + b·q        (`a`, `b` natural numbers).

For a rectangle with rational vertices, `p` is the real horizontal step and `q` the imaginary
vertical step; nothing below uses this. The rows of a coefficient table `P` in the format of
`RetainedRectangleSubdivision.rectangle` are

    ap3 horizontalF a b (meshData P c p q) = p · P(node c p q a b)      (`horizontal_at`),
    ap3 verticalF   b a (meshData P c p q) = q · P(node c p q a b)      (`vertical_at`),

so that `rectangle horizontalF verticalF x y (meshData P c p q) w h` is the left-endpoint contour
sum of `P` around the mesh parallelogram with corners `node (x, y)`, `node (x+w, y)`,
`node (x+w, y+h)`, `node (x, y+h)`, in the counterclockwise order of the four sides.

Also proved, for arbitrary terms in an arbitrary context: the nodes are canonical
(`node_canonical`); consecutive nodes differ by the steps (`node_step_first`, `node_step_second`,
for canonical steps); and `|c| ≤ K/E`, `|p| ≤ A/E`, `|q| ≤ A/E` give
`|node c p q a b| ≤ (K + a·A + b·A)/E` (`node_bounded`).

Not proved here: nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical evaluate qadd qmul qadd_canonical)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalNaturalScale (natScale naturalPoint natScale_add natScale_one_canonical
  natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The node `c + a·p + b·q` of the mesh. -/
def node (c p q a b : PTm n) : PTm n := qadd c (qadd (natScale a p) (natScale b q))

/-- The datum of the rows: the table, the base point and the two steps. -/
def meshData (P c p q : PTm n) : PTm n := pairT P (pairT c (pairT p q))

private def sampleAt (a b u : PTm n) : PTm n :=
  evaluate (fstT u) (node (fstT (sndT u)) (fstT (sndT (sndT u))) (sndT (sndT (sndT u))) a b)

private def horizontalAt (a b u : PTm n) : PTm n := qmul (fstT (sndT (sndT u))) (sampleAt a b u)

private def verticalAt (b a u : PTm n) : PTm n := qmul (sndT (sndT (sndT u))) (sampleAt a b u)

/-- The horizontal row: running index first, fixed index second. -/
def horizontalF : PR 3 := PTm.toPR (horizontalAt (var 0) (var 1) (var 2) : PTm 3)

/-- The vertical row: running index first, fixed index second. -/
def verticalF : PR 3 := PTm.toPR (verticalAt (var 0) (var 1) (var 2) : PTm 3)

ipra_subst node
ipra_subst meshData
ipra_subst sampleAt
ipra_subst horizontalAt
ipra_subst verticalAt

private theorem sample_at (a b P c p q : PTm n) :
    Γ ⊢[PRAAx] sampleAt a b (meshData P c p q) ≐ evaluate P (node c p q a b) := by
  have f := fst_pair (Γ := Γ) P (pairT c (pairT p q))
  have g := snd_pair (Γ := Γ) P (pairT c (pairT p q))
  unfold sampleAt
  ipra_congr (evaluate (var 0) (node (var 1) (var 2) (var 3) (var 4) (var 5)) : PTm 6)
    with [f,g.fstE,g.sndE.fstE,g.sndE.sndE,.eqRefl a,.eqRefl b] using [meshData]

/-- The horizontal sample at the node `(a, b)`. -/
theorem horizontal_at (a b P c p q : PTm n) :
    Γ ⊢[PRAAx] ap3 horizontalF a b (meshData P c p q) ≐ qmul p (evaluate P (node c p q a b)) := by
  let u := meshData P c p q
  have e : Γ ⊢[PRAAx] ap3 horizontalF a b u ≐ horizontalAt a b u := by
    change Γ ⊢[PRAAx] LeanProofs.ConciseIPRA.PTm.app horizontalF ![a,b,u] ≐ horizontalAt a b u
    simpa only [horizontalF,subst_horizontalAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (horizontalAt (var 0) (var 1) (var 2) : PTm 3) ![a,b,u]
  have step : Γ ⊢[PRAAx] fstT (sndT (sndT (meshData P c p q))) ≐ p :=
    (snd_pair P (pairT c (pairT p q))).sndE.fstE
  exact e.eqTrans (qmul_congr step (sample_at a b P c p q))

/-- The vertical sample at the node `(a, b)`: the running index `b` is the first argument. -/
theorem vertical_at (a b P c p q : PTm n) :
    Γ ⊢[PRAAx] ap3 verticalF b a (meshData P c p q) ≐ qmul q (evaluate P (node c p q a b)) := by
  let u := meshData P c p q
  have e : Γ ⊢[PRAAx] ap3 verticalF b a u ≐ verticalAt b a u := by
    change Γ ⊢[PRAAx] LeanProofs.ConciseIPRA.PTm.app verticalF ![b,a,u] ≐ verticalAt b a u
    simpa only [verticalF,subst_verticalAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (verticalAt (var 0) (var 1) (var 2) : PTm 3) ![b,a,u]
  have step : Γ ⊢[PRAAx] sndT (sndT (sndT (meshData P c p q))) ≐ q :=
    (snd_pair P (pairT c (pairT p q))).sndE.sndE
  exact e.eqTrans (qmul_congr step (sample_at a b P c p q))

/-! ## The nodes -/

theorem node_canonical (c p q a b : PTm n) : Γ ⊢[PRAAx] canonical (node c p q a b) :=
  qadd_canonical _ _

theorem step_identity_first (c X p Y : PTm n) (hp : Γ ⊢[PRAAx] canonical p) :
    Γ ⊢[PRAAx] qsub (qadd c (qadd (qadd X p) Y)) (qadd c (qadd X Y)) ≐ p := by
  ipra_gauss_eq with [hp]

theorem step_identity_second (c X q Y : PTm n) (hq : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] qsub (qadd c (qadd X (qadd Y q))) (qadd c (qadd X Y)) ≐ q := by
  ipra_gauss_eq with [hq]

theorem scale_succ (a p : PTm n) (hp : Γ ⊢[PRAAx] canonical p) :
    Γ ⊢[PRAAx] natScale (a+one) p ≐ qadd (natScale a p) p :=
  (natScale_add a one p).eqTrans (qadd_congr (.eqRefl _) (natScale_one_canonical p hp))

/-- One step in the first direction. -/
theorem node_step_first (c p q a b : PTm n) (hp : Γ ⊢[PRAAx] canonical p) :
    Γ ⊢[PRAAx] qsub (node c p q (a+one) b) (node c p q a b) ≐ p :=
  (qsub_congr (qadd_congr (.eqRefl c) (qadd_congr (scale_succ a p hp) (.eqRefl _))) (.eqRefl _)).eqTrans
    (step_identity_first c (natScale a p) p (natScale b q) hp)

/-- One step in the second direction. -/
theorem node_step_second (c p q a b : PTm n) (hq : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] qsub (node c p q a (b+one)) (node c p q a b) ≐ q :=
  (qsub_congr (qadd_congr (.eqRefl c) (qadd_congr (.eqRefl _) (scale_succ b q hq))) (.eqRefl _)).eqTrans
    (step_identity_second c (natScale a p) q (natScale b q) hq)

theorem scale_bounded (a p A E : PTm n) (hE : Γ ⊢[PRAAx] le one E) (hp : Γ ⊢[PRAAx] bounded p A E) :
    Γ ⊢[PRAAx] bounded (natScale a p) (a*A) E :=
  bound_congr (natScale_as_product a p).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_left hE (natural_point_bound a) hp)

/-- The modulus of a node. -/
theorem node_bounded (c p q a b K A E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] bounded c K E) (hp : Γ ⊢[PRAAx] bounded p A E) (hq : Γ ⊢[PRAAx] bounded q A E) :
    Γ ⊢[PRAAx] bounded (node c p q a b) (K+(a*A+b*A)) E :=
  bounded_sum_same _ _ _ _ _ hE hc
    (bounded_sum_same _ _ _ _ _ hE (scale_bounded a p A E hE hp) (scale_bounded b q A E hE hq))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowMesh
