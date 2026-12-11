import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelGridMesh
import IPRADerivations.Analysis.Geometry.Grids.RectangularGridIndex
import IPRADerivations.Foundations.SequenceComposition
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! The fixed ordinary selector stores the centered vertices of the
right report rectangle in their native table coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ChangedLevelGridMesh (subst_centeredVertex)
open QuadraticRightBoxGrid (centeredVertex)
open RectangularGridIndex (column row index last coordinate_bounds at_index)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def horizontalSpan (S first : PTm n) : PTm n := monus (num 4*S) first

def verticalSpan (S H : PTm n) : PTm n := two*(S*H)

private def gridData (J S H first : PTm n) : PTm n :=
  pairT (pairT J (pairT S H)) (pairT first (horizontalSpan S first))

private def pointBody : PTm 2 :=
  let data := var 1
  let chart := fstT data
  let dimensions := sndT chart
  let realRange := sndT data
  let width := sndT realRange
  centeredVertex (fstT chart) (fstT dimensions) (sndT dimensions)
    (fstT realRange+column width (var 0)) (row width (var 0))

/-- Row-major sequence of the exact report vertices from the first real
address through four, including both ordinate endpoints. -/
def points (J S H first : PTm n) : PTm n :=
  sequence pointBody (succ (horizontalSpan S first)*succ (verticalSpan S H)) (gridData J S H first)

ipra_subst points [horizontalSpan, verticalSpan, gridData, one, two]

theorem points_length (J S H first : PTm n) :
    Γ ⊢[PRAAx] length (points J S H first) ≐ succ (horizontalSpan S first)*succ (verticalSpan S H) :=
  sequence_length _ _ _

private theorem points_length_last (J S H first : PTm n) :
    Γ ⊢[PRAAx] length (points J S H first) ≐ succ (last (horizontalSpan S first) (verticalSpan S H)) :=
  (points_length J S H first).eqTrans
    (Common.pos_of_one_le (Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _)))

private theorem point_body_at (J S H first u : PTm n) :
    Γ ⊢[PRAAx] inst2 pointBody u (gridData J S H first) ≐
      centeredVertex J S H (first+column (horizontalSpan S first) u) (row (horizontalSpan S first) u) := by
  let data := gridData J S H first
  have chart : Γ ⊢[PRAAx] fstT (fstT data) ≐ J := by ipra_pair_simp using [data, gridData]
  have scale : Γ ⊢[PRAAx] fstT (sndT (fstT data)) ≐ S := by ipra_pair_simp using [data, gridData]
  have height : Γ ⊢[PRAAx] sndT (sndT (fstT data)) ≐ H := by ipra_pair_simp using [data, gridData]
  have left : Γ ⊢[PRAAx] fstT (sndT data) ≐ first := by ipra_pair_simp using [data, gridData]
  have span : Γ ⊢[PRAAx] sndT (sndT data) ≐ horizontalSpan S first := by ipra_pair_simp using [data, gridData]
  simp only [pointBody, inst2, subst_centeredVertex, RectangularGridIndex.subst_column,
    RectangularGridIndex.subst_row, subst_fstT, subst_sndT, PTm.subst_add, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] centeredVertex (fstT (fstT data)) (fstT (sndT (fstT data))) (sndT (sndT (fstT data)))
    (fstT (sndT data)+column (sndT (sndT data)) u) (row (sndT (sndT data)) u) ≐
    centeredVertex J S H (first+column (horizontalSpan S first) u) (row (horizontalSpan S first) u)
  ipra_congr! with [chart, scale, height, left, span] using [subst_centeredVertex]

theorem entry_at (J S H first u : PTm n)
    (firstFits : Γ ⊢[PRAAx] le first (num 4*S))
    (hu : Γ ⊢[PRAAx] lt u (length (points J S H first))) :
    let W := horizontalSpan S first
    let x := first+column W u
    let y := row W u
    Γ ⊢[PRAAx] (entry (points J S H first) u ≐ centeredVertex J S H x y) ⋏
      le first x ⋏ le x (num 4*S) ⋏ le y (verticalSpan S H) := by
  intro W x y
  have actual := lt_congr (.eqRefl _) (points_length J S H first) hu
  have indexFits := Order.le_of_lt_succ (lt_congr (.eqRefl _) (points_length_last J S H first) hu)
  ipra_rcases coordinate_bounds W (verticalSpan S H) u indexFits as ⟨realFits, imagFits⟩
  have read := (sequence_decode pointBody actual).eqTrans (point_body_at J S H first u)
  have bound : Γ ⊢[PRAAx] le x (num 4*S) :=
    le_congr (.eqRefl _) (eq_add_of_le firstFits).eqSymm (add_le_add_left first realFits)
  exact .andI read (.andI (le_add_right _ _) (.andI bound imagFits))

/-- Every displayed report vertex has its exact stored address. -/
theorem at_vertex (J S H first x y : PTm n)
    (hfirst : Γ ⊢[PRAAx] le first x) (hx : Γ ⊢[PRAAx] le x (num 4*S))
    (hy : Γ ⊢[PRAAx] le y (verticalSpan S H)) :
    let W := horizontalSpan S first
    let u := index W (monus x first) y
    Γ ⊢[PRAAx] lt u (length (points J S H first)) ⋏
      (entry (points J S H first) u ≐ centeredVertex J S H x y) := by
  intro W u
  have firstFits := le_trans hfirst hx
  have sumFits : Γ ⊢[PRAAx] le (first+monus x first) (first+W) :=
    le_congr (eq_add_of_le hfirst) (eq_add_of_le firstFits) hx
  have offsetFits : Γ ⊢[PRAAx] le (monus x first) W := by ipra_le! with [sumFits]
  ipra_rcases at_index W (verticalSpan S H) (monus x first) y offsetFits hy as ⟨within, atX, atY⟩
  have live := lt_congr (.eqRefl _) (points_length_last J S H first).eqSymm (Order.lt_succ_of_le within)
  have read := (entry_at J S H first u (le_trans hfirst hx) live).andE₁
  have horizontal := (congrAdd (.eqRefl first) atX).eqTrans (eq_add_of_le hfirst).eqSymm
  have point : Γ ⊢[PRAAx] centeredVertex J S H (first+column W u) (row W u) ≐ centeredVertex J S H x y := by
    ipra_congr! with [horizontal, atY] using [subst_centeredVertex]
  exact .andI live (read.eqTrans point)

#print axioms entry_at
#print axioms at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportGrid
