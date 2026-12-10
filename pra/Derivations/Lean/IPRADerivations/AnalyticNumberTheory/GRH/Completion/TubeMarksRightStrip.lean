import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksRootSum

/-!
# The right side: the root sum of a nonprincipal split on the strip `2 ≤ Re ≤ 4`, without a tube

The folds fix the right side of the rectangle family at real part `2`. No choice of marks moves it,
so a tube around the line `Re = 2` would be a hypothesis on the root list
(`TubeMarksNodes.offRightTube J S e R`: every root has real part at distance at least `e/S` from
`2`; with it `TubeMarksRootSum.right_nodes_apart` treats the right side like the other three).

For the nonprincipal tables the tube is not needed on the right side: the root product of the
scheduled split has the margin `1/8` at every vertex of the report mesh with real part between `2`
and `4` (`RetainedTaylorRightStripSplitMargin.split_lower`, stage `k ≥ 550`). With
`TubeMarksRootSum.budgeted_product_margin` (`D = 8`) and the scheduled budget of the split:

* `right_strip_log_derivative`: for the character with ordinal `b` modulo `q`, the table
  `S = source … J (k+1)` and the root list `R = roots … J k` of its split, at the vertex
  `z = centeredVertex J Sm H i j` with `2·Sm ≤ i ≤ 4·Sm`, `j ≤ 2·Sm·H`, `H ≤ J + 8`:

      `|S'(z)/S(z) − Σ_i 1/(z − R_i)| ≤ (8 + M·(8·16))/2^(k+1)`.

Not proved here (explicit hypotheses): `q = succ (pred q)`, `b < count q`, `1 ≤ Sm`, the position of
the vertex, `550 ≤ k`, the success tag of the split, the disk `|z| ≤ anchor J` (the existing
`RetainedTaylorRightEdgeSplitMargin.vertex_radius` gives only `anchor J + 1`, which is the radius of
the value error but one more than the radius allowed for the derivative error), and the slope
`|S'(z)| ≤ M` at the vertex. The statement is at the vertices `centeredVertex` of the report mesh;
the identification of the nodes `SplitLogDerivModel.nodeV` of the right side with these vertices
(`RetainedHorizontalContourGeometry.top_centered`, `bottom_centered` are the two extreme cases) is
not carried out here. Nothing is derived for the principal table.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksRightStrip

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (block count)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open TubeMarksRootSum (budgeted_product_margin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `2·8 ≤ 2^(k+1)` for `550 ≤ k`. -/
theorem sixteen_le_unit (k : PTm n) (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] le (two*num 8) (unit (succ k)) := by
  have h4 : Γ ⊢[PRAAx] le (num 4) (succ k) :=
    le_trans (le_of_eq_add (d := num 547) (by ipra_ring)) (Common.succ_le_succ hk)
  have h16 : Γ ⊢[PRAAx] le (num 16) (unit (succ k)) :=
    le_congr (pw_numeral 2 4) (.eqRefl _) (GaussianExponentialReference.unit_monotone h4)
  exact le_congr (by ipra_ring) (.eqRefl _) h16

/-- **A nonprincipal table against its split on the right strip**, with the margin `1/8` of the
root product at the vertices of the report mesh in place of a tube around the line `Re = 2`. -/
theorem right_strip_log_derivative (q b J k Sm H i j M : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hS : Γ ⊢[PRAAx] le one Sm) (hleft : Γ ⊢[PRAAx] le (two*Sm) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*Sm)) (hj : Γ ⊢[PRAAx] le j (two*(Sm*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded (centeredVertex J Sm H i j) (anchor J) one)
    (slope : let T := entry (block q) b
      Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate
        (NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k))
        (centeredVertex J Sm H i j)) M one) :
    let T := entry (block q) b
    let C := NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k)
    let R := NonprincipalExponentTaylorSplit.roots (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate C (centeredVertex J Sm H i j))
        (evaluate C (centeredVertex J Sm H i j)))
      (rootSum R (length R) (centeredVertex J Sm H i j)) (num 8+M*(num 8*(two*num 8)))
      (unit (succ k)) := by
  intro T C R
  have hq1 : Γ ⊢[PRAAx] le one q := le_congr (.eqRefl _) hq.eqSymm (Common.one_le_succ (pred q))
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status C (horizon q J (succ k)) ≐ one :=
    (GaussianTaylorSplitCore.returned_status C (horizon q J (succ k)) (splitStage q J k)).eqSymm.eqTrans
      hs
  exact budgeted_product_margin C (horizon q J (succ k)) (splitStage q J k)
    (centeredVertex J Sm H i j) (anchor J) (succ k) (num 8) M
    (NonprincipalExponentTaylorSplit.source_length _ _ _ _ _) htag
    (RetainedTaylorSplitValueError.scheduled_budget q b J k hq hb hs) hz
    (Common.one_le_succ (num 7))
    (RetainedTaylorRightStripSplitMargin.split_lower q b J k Sm H i j hq1 hb hS hleft hright hj hJ
      hk hs) slope (sixteen_le_unit k hk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksRightStrip
