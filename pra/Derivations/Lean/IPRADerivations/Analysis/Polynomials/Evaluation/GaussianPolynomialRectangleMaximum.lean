import IPRADerivations.Analysis.Geometry.Grids.GaussianSquareGrid
import IPRADerivations.Analysis.Optimization.RationalBoundaryMaximum
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialAxialGrowth
import IPRADerivations.Core.EvalTactics

/-! The interior growth of the literal polynomial score pays the
finite rectangle maximum at every point of the original square grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialRectangleMaximum

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientL1 (coefficientNorm)
open GaussianEuclideanDistanceName (fraction)
open GaussianPolynomialAxialGrowth (score no_axial_maximum)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalTranslation (translated)
open GaussianSquareGrid (node axial_neighbors)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalBoundaryMaximum (neighborsIn neighborBounds interiorGrowth boundaryUpper boundary_maximum)
open RectangularGridIndex (last edge rightIndex leftIndex upIndex downIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def data (C z b W H E F : PTm n) : PTm n :=
  pairT (pairT W H) (pairT (pairT z b) (pairT C (pairT E F)))

private def scoreAt (C z b W E F i : PTm n) : PTm n := score C (node z b W i) E F

ipra_subst data
ipra_subst scoreAt [score, RationalConvexSecants.scale]

private def scoreBody : PTm 2 :=
  let a := var 1
  let w := fstT (fstT a)
  let z := fstT (fstT (sndT a))
  let b := sndT (fstT (sndT a))
  let p := sndT (sndT a)
  scoreAt (fstT p) z b w (fstT (sndT p)) (sndT (sndT p)) (var 0)

private def scoreF : PR 2 := PTm.toPR scoreBody

private def edgeBody : PTm 2 := edge (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)

private def neighborBody (f : PTm 2) : PTm 2 := inst2 f (fstT (fstT (var 1))) (var 0)
private def rightBody : PTm 2 := neighborBody (rightIndex (var 0) (var 1))
private def leftBody : PTm 2 := neighborBody (leftIndex (var 0) (var 1))
private def upBody : PTm 2 := neighborBody (upIndex (var 0) (var 1))
private def downBody : PTm 2 := neighborBody (downIndex (var 0) (var 1))

private theorem score_at (C z b W H E F i : PTm n) :
    Γ ⊢[PRAAx] ap2 scoreF i (data C z b W H E F) ≐ scoreAt C z b W E F i := by
  refine (toPR_eq (Γ := Γ) scoreBody ![i, data C z b W H E F]).eqTrans ?_
  simp only [scoreBody, subst_scoreAt, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp using [data]

private theorem edge_at (C z b W H E F i : PTm n) :
    Γ ⊢[PRAAx] inst2 edgeBody i (data C z b W H E F) ≐ edge W H i := by
  simp only [inst2, edgeBody, RectangularGridIndex.subst_edge, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp using [data]

private theorem neighbor_at (f : PTm 2) (C z b W H E F i : PTm n) :
    Γ ⊢[PRAAx] inst2 (neighborBody f) i (data C z b W H E F) ≐ inst2 f W i := by
  change Γ ⊢[PRAAx] Syn.subst ![i, data C z b W H E F] (neighborBody f) ≐ _
  simp only [neighborBody, subst_inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp using [data]

private theorem right_at (C z b W H E F i : PTm n) :
    Γ ⊢[PRAAx] inst2 rightBody i (data C z b W H E F) ≐ rightIndex W i := by
  simpa only [inst2, rightBody, RectangularGridIndex.subst_rightIndex, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    using neighbor_at (rightIndex (var 0) (var 1)) C z b W H E F i

private theorem left_at (C z b W H E F i : PTm n) :
    Γ ⊢[PRAAx] inst2 leftBody i (data C z b W H E F) ≐ leftIndex W i := by
  simpa only [inst2, leftBody, RectangularGridIndex.subst_leftIndex, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    using neighbor_at (leftIndex (var 0) (var 1)) C z b W H E F i

private theorem up_at (C z b W H E F i : PTm n) :
    Γ ⊢[PRAAx] inst2 upBody i (data C z b W H E F) ≐ upIndex W i := by
  simpa only [inst2, upBody, RectangularGridIndex.subst_upIndex, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    using neighbor_at (upIndex (var 0) (var 1)) C z b W H E F i

private theorem down_at (C z b W H E F i : PTm n) :
    Γ ⊢[PRAAx] inst2 downBody i (data C z b W H E F) ≐ downIndex W i := by
  simpa only [inst2, downBody, RectangularGridIndex.subst_downIndex, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    using neighbor_at (downIndex (var 0) (var 1)) C z b W H E F i

private theorem neighbor_score (C z b W H E F j k t : PTm n)
    (loc : Γ ⊢[PRAAx] j ≐ k) (point : Γ ⊢[PRAAx] node z b W k ≐ t) :
    Γ ⊢[PRAAx] ap2 scoreF j (data C z b W H E F) ≐ score C t E F := by
  refine (congrAp2 scoreF loc (.eqRefl _)).eqTrans ((score_at C z b W H E F k).eqTrans ?_)
  ipra_congr (score (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl C, point, .eqRefl E, .eqRefl F] using [scoreAt, score, RationalConvexSecants.scale]

private theorem growth_at (C N z b W H E F V U A B i : PTm n)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ N) (hN : Γ ⊢[PRAAx] le (num 3) N)
    (hU : Γ ⊢[PRAAx] le one U) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (last W H)) (off : Γ ⊢[PRAAx] neg (edge W H i ≐ one))
    (hValue : Γ ⊢[PRAAx] bounded (evaluate C (node z b W i)) V U)
    (hCoef : Γ ⊢[PRAAx] rationalLE (coefficientNorm (translated C N (node z b W i))) (fraction A B))
    (hStep : Γ ⊢[PRAAx] lt (two*F*V*A) (E*U*B*(b*b))) :
    let x := data C z b W H E F
    Γ ⊢[PRAAx] neighborsIn rightBody leftBody upBody downBody (last W H) i x ⋏
      neg (neighborBounds scoreF rightBody leftBody upBody downBody i x) := by
  intro x
  ipra_rcases (axial_neighbors z b W H i hb hi off) as ⟨⟨hr, tr⟩, ⟨hl, tl⟩, ⟨hu, tu⟩, ⟨hd, td⟩⟩
  have right := right_at (Γ := Γ) C z b W H E F i
  have left := left_at (Γ := Γ) C z b W H E F i
  have up := up_at (Γ := Γ) C z b W H E F i
  have down := down_at (Γ := Γ) C z b W H E F i
  refine .andI (.andI (le_congr right.eqSymm (.eqRefl _) hr)
    (.andI (le_congr left.eqSymm (.eqRefl _) hl)
      (.andI (le_congr up.eqSymm (.eqRefl _) hu) (le_congr down.eqSymm (.eqRefl _) hd)))) ?_
  have center := score_at (Γ := Γ) C z b W H E F i
  have pr := neighbor_score C z b W H E F _ _ _ right tr
  have pl := neighbor_score C z b W H E F _ _ _ left tl
  have pu := neighbor_score C z b W H E F _ _ _ up tu
  have pd := neighbor_score C z b W H E F _ _ _ down td
  have grows := no_axial_maximum C N (node z b W i) V U A B b E F hlen hN hU hB hb hValue hCoef hStep
  unfold neighborBounds
  ipra_enter [marked] with [center, pr, pl, pu, pd, grows]
  ipra_rcases marked as ⟨r, l, u, d⟩
  exact grows.impE (.andI (rationalLE_congr pr center r) (.andI (rationalLE_congr pl center l)
    (.andI (rationalLE_congr pu center u) (rationalLE_congr pd center d))))

/-- Bounds on the polynomial and its translated coefficient buffers at
the actual interior grid nodes. -/
def interiorCaps (C N z b W H V U A B : PTm n) : Fm PTm n :=
  .all (le (var 0) (last (Syn.shift W) (Syn.shift H)) ⟶
    neg (edge (Syn.shift W) (Syn.shift H) (var 0) ≐ one) ⟶
    let w := node (Syn.shift z) (Syn.shift b) (Syn.shift W) (var 0)
    bounded (evaluate (Syn.shift C) w) (Syn.shift V) (Syn.shift U) ⋏
      rationalLE (coefficientNorm (translated (Syn.shift C) (Syn.shift N) w)) (fraction (Syn.shift A) (Syn.shift B)))

/-- The desired upper score bound on the literal boundary points. -/
def boundaryCaps (C z b W H E F L : PTm n) : Fm PTm n :=
  .all (le (var 0) (last (Syn.shift W) (Syn.shift H)) ⟶ (edge (Syn.shift W) (Syn.shift H) (var 0) ≐ one) ⟶
    rationalLE (scoreAt (Syn.shift C) (Syn.shift z) (Syn.shift b) (Syn.shift W)
      (Syn.shift E) (Syn.shift F) (var 0)) (Syn.shift L))

ipra_subst interiorCaps [Syn.subst_shift, Syn.shift_subst]
ipra_subst boundaryCaps [Syn.subst_shift, Syn.shift_subst]

/-- At the explicit axial resolution, a boundary bound for the
perturbed polynomial score holds at every point in the square grid. -/
theorem rectangle_score_le (C N z b W H E F V U A B L i : PTm n)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ N) (hN : Γ ⊢[PRAAx] le (num 3) N)
    (hU : Γ ⊢[PRAAx] le one U) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (last W H)) (hStep : Γ ⊢[PRAAx] lt (two*F*V*A) (E*U*B*(b*b)))
    (inside : Γ ⊢[PRAAx] interiorCaps C N z b W H V U A B)
    (boundary : Γ ⊢[PRAAx] boundaryCaps C z b W H E F L) :
    Γ ⊢[PRAAx] rationalLE (score C (node z b W i) E F) L := by
  let x := data C z b W H E F
  have grows : Γ ⊢[PRAAx] interiorGrowth scoreF edgeBody rightBody leftBody upBody downBody (last W H) x := by
    unfold interiorGrowth
    ipra_enter [atIndex, off] with [hlen, hN, hU, hB, hb, hStep, inside] using [x, subst_data,
      RectangularGridIndex.subst_last, subst_interiorCaps]
    let j : PTm (n+1) := var 0
    let s (a : PTm n) : PTm (n+1) := Syn.shift a
    let X := data (s C) (s z) (s b) (s W) (s H) (s E) (s F)
    let Δ := neg (inst2 edgeBody j X ≐ one) :: le j (last (s W) (s H)) :: Γ.map Fm.shift
    have border := edge_at (Γ := Δ) (s C) (s z) (s b) (s W) (s H) (s E) (s F) j
    have no : Δ ⊢[PRAAx] neg (edge (s W) (s H) j ≐ one) := by
      ipra_enter [edge] with [off, border]
      exact off.impE (border.eqTrans edge)
    ipra_specialize inside at j as caps with [atIndex, no] using [interiorCaps,
      RectangularGridIndex.subst_last, RectangularGridIndex.subst_edge, GaussianSquareGrid.subst_node]
    exact growth_at (s C) (s N) (s z) (s b) (s W) (s H) (s E) (s F)
      (s V) (s U) (s A) (s B) j hlen hN hU hB hb atIndex no caps.andE₁ caps.andE₂ hStep
  have border : Γ ⊢[PRAAx] boundaryUpper scoreF edgeBody (last W H) x L := by
    unfold boundaryUpper
    ipra_enter [atIndex, edge] with [boundary] using [x, subst_data, RectangularGridIndex.subst_last, subst_boundaryCaps]
    let j : PTm (n+1) := var 0
    let s (a : PTm n) : PTm (n+1) := Syn.shift a
    have actualEdge := (edge_at (s C) (s z) (s b) (s W) (s H) (s E) (s F) j).eqSymm.eqTrans edge
    ipra_specialize boundary at j as pay with [atIndex, actualEdge] using [boundaryCaps,
      RectangularGridIndex.subst_last, RectangularGridIndex.subst_edge, subst_scoreAt]
    exact rationalLE_congr (score_at (s C) (s z) (s b) (s W) (s H) (s E) (s F) j).eqSymm (.eqRefl _) pay
  exact rationalLE_congr (score_at C z b W H E F i) (.eqRefl _)
    (boundary_maximum scoreF edgeBody rightBody leftBody upBody downBody (last W H) x L i hi grows border)

#print axioms rectangle_score_le

end LeanProofs.IPRA.Analysis.GaussianPolynomialRectangleMaximum
