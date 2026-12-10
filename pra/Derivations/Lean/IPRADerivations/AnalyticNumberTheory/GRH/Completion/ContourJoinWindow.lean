import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourWindowRetained
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-!
# The rows of a coefficient table on the rectangle of the pole rows

The pole rows of `ContourCountRoots` are sampled on the rectangle with first abscissa index `l`,
ordinate index `0`, at the nodes `centered J x S j U`. The rows of a coefficient table `P`
(`ContourWindowMesh.horizontalF`, `verticalF`, here `tableH`, `tableV`) with the datum

  `tableDatum P J l S U = meshData P (centered J l S 0 U) (point 1 S 0 0) (contourStep S)`

sample `(1/S)·P(z)` and `(i/S)·P(z)` at the node `z = centered J (l+a) S b U`
(`table_horizontal_at`, `table_vertical_at`, for `S ≥ 1`).

`ContourWindowRetained.retained_rectangle_small` bounds the rectangle sum with base index `l` on the
rectangle with corner `(0, 0)`. The pole rows use the corner `(l, 0)`. Proved here:

* `table_horizontal_samples`, `table_vertical_samples`: the rows with base index `0` at the index
  `a` and the rows with base index `l` at the index `a'` have equal samples when `0 + a = l + a'`;
* `table_rectangle_shift`: the rectangle sum with base index `0` and corner `(l, 0)` equals the
  rectangle sum with base index `l` and corner `(0, 0)`
  (`ContourJoinSamples.rectangle_samples_congr`);
* `table_rectangle_bounded`: for a table `P` of length `d+1` with `|P| ≤ M` on `|w| ≤ 2·Ld`
  (`Ld ≥ 1`), a base point `|centered J l S 0 U| ≤ K/S`, `2 ≤ Ld·S`, `K + W + H ≤ Ld·S` and
  `H·W·16·M / (S·(Ld·S)²) ≤ e/T`, the rectangle sum of the rows of `P` on the rectangle of the pole
  rows (corner `(l, 0)`, `W` cells wide, `H` cells high) has norm at most `e/T`.

Not proved here: the cap of `P` on the disk, the bound `K` of the base point and the order
relations are hypotheses. The table is evaluated in the coordinate of `centered`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReconstruction (evaluate_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open FinitePolePilotChain (diskCap)
open RetainedHorizontalContourGeometry (point centered)
open RetainedRightContourRootSum (contourStep)
open RetainedRectangleSubdivision (rectangle)
open ContourWindowNodes (centered_node)
open ContourWindowSmall (denominator_positive)
open ContourWindowRetained (retained_rectangle_small)
open ContourJoinSamples (samplesEqual rectangle_samples_congr)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rows of a coefficient table on a parallelogram mesh. -/
abbrev tableH : PR 3 := ContourWindowMesh.horizontalF
abbrev tableV : PR 3 := ContourWindowMesh.verticalF

/-- The datum of the rows of the table `P` on the mesh of the pole rows with scale `S` and half
height `U`, with base abscissa index `l`. -/
def tableDatum (P J l S U : PTm n) : PTm n :=
  ContourWindowMesh.meshData P (centered J l S zero U) (point one S zero zero) (contourStep S)

ipra_subst tableDatum

theorem centered_index_congr (J S b U : PTm n) {x x' : PTm n} (h : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] centered J x S b U ≐ centered J x' S b U := by
  ipra_congr (centered (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl J, h, .eqRefl S, .eqRefl b, .eqRefl U]

/-- The horizontal sample of the table at the node `centered J (l+a) S b U`. -/
theorem table_horizontal_at (P J l S U a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] ap3 tableH a b (tableDatum P J l S U) ≐
      qmul (point one S zero zero) (evaluate P (centered J (l+a) S b U)) :=
  (ContourWindowMesh.horizontal_at a b P (centered J l S zero U) (point one S zero zero)
    (contourStep S)).eqTrans
    (qmul_congr (.eqRefl _) (evaluate_congr (.eqRefl P) (centered_node J l S U a b hS).eqSymm))

/-- The vertical sample of the table at the node `centered J (l+a) S b U`. -/
theorem table_vertical_at (P J l S U a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] ap3 tableV b a (tableDatum P J l S U) ≐
      qmul (contourStep S) (evaluate P (centered J (l+a) S b U)) :=
  (ContourWindowMesh.vertical_at a b P (centered J l S zero U) (point one S zero zero)
    (contourStep S)).eqTrans
    (qmul_congr (.eqRefl _) (evaluate_congr (.eqRefl P) (centered_node J l S U a b hS).eqSymm))

theorem table_horizontal_shift (P J l S U a a' b : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] zero+a ≐ l+a') :
    Γ ⊢[PRAAx] ap3 tableH a b (tableDatum P J zero S U) ≐ ap3 tableH a' b (tableDatum P J l S U) :=
  (table_horizontal_at P J zero S U a b hS).eqTrans
    ((qmul_congr (.eqRefl _) (evaluate_congr (.eqRefl P) (centered_index_congr J S b U h))).eqTrans
      (table_horizontal_at P J l S U a' b hS).eqSymm)

theorem table_vertical_shift (P J l S U a a' b : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] zero+a ≐ l+a') :
    Γ ⊢[PRAAx] ap3 tableV b a (tableDatum P J zero S U) ≐ ap3 tableV b a' (tableDatum P J l S U) :=
  (table_vertical_at P J zero S U a b hS).eqTrans
    ((qmul_congr (.eqRefl _) (evaluate_congr (.eqRefl P) (centered_index_congr J S b U h))).eqTrans
      (table_vertical_at P J l S U a' b hS).eqSymm)

/-- A horizontal side: the running index is the abscissa index. -/
theorem table_horizontal_samples (P J l S U a a' b m : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] zero+a ≐ l+a') :
    Γ ⊢[PRAAx] samplesEqual tableH tableH a b (tableDatum P J zero S U) a' b (tableDatum P J l S U) m := by
  refine .allI (.impI ?_)
  let s (x : PTm n) : PTm (n+1) := Syn.shift x
  let j : PTm (n+1) := var 0
  let Δ := lt j (s m) :: Γ.map Fm.shift
  have hS' : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have h' : Δ ⊢[PRAAx] zero+s a ≐ s l+s a' := by
    simpa only [s, Syn.shift, PTm.subst_add, ConciseIPRA.PTm.subst_zero] using (Order.shift_eq h).wk
  have move : Δ ⊢[PRAAx] zero+(s a+j) ≐ s l+(s a'+j) :=
    (by ipra_ring : Δ ⊢[PRAAx] zero+(s a+j) ≐ (zero+s a)+j).eqTrans
      ((congrAdd h' (.eqRefl j)).eqTrans (by ipra_ring))
  simpa only [s, j, Δ, Syn.shift, subst_tableDatum, ConciseIPRA.PTm.subst_zero] using
    table_horizontal_shift (Γ := Δ) (s P) (s J) (s l) (s S) (s U) (s a+j) (s a'+j) (s b) hS' move

/-- A vertical side: the running index is the ordinate index, the abscissa index is fixed. -/
theorem table_vertical_samples (P J l S U a a' b m : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] zero+a ≐ l+a') :
    Γ ⊢[PRAAx] samplesEqual tableV tableV b a (tableDatum P J zero S U) b a' (tableDatum P J l S U) m := by
  refine .allI (.impI ?_)
  let s (x : PTm n) : PTm (n+1) := Syn.shift x
  let j : PTm (n+1) := var 0
  let Δ := lt j (s m) :: Γ.map Fm.shift
  have hS' : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have h' : Δ ⊢[PRAAx] zero+s a ≐ s l+s a' := by
    simpa only [s, Syn.shift, PTm.subst_add, ConciseIPRA.PTm.subst_zero] using (Order.shift_eq h).wk
  simpa only [s, j, Δ, Syn.shift, subst_tableDatum, ConciseIPRA.PTm.subst_zero] using
    table_vertical_shift (Γ := Δ) (s P) (s J) (s l) (s S) (s U) (s a) (s a') (s b+j) hS' h'

/-- The rectangle sum with base index `0` and corner `(l, 0)` is the rectangle sum with base index
`l` and corner `(0, 0)`. -/
theorem table_rectangle_shift (P J l S U W H : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] rectangle tableH tableV l zero (tableDatum P J zero S U) W H ≐
      rectangle tableH tableV zero zero (tableDatum P J l S U) W H :=
  rectangle_samples_congr tableH tableV tableH tableV l zero (tableDatum P J zero S U) zero zero
    (tableDatum P J l S U) W H
    (table_horizontal_samples P J l S U l zero zero W hS (by ipra_ring))
    (table_horizontal_samples P J l S U l zero (zero+H) W hS (by ipra_ring))
    (table_vertical_samples P J l S U (l+W) (zero+W) zero H hS (by ipra_ring))
    (table_vertical_samples P J l S U l zero zero H hS (by ipra_ring))

/-- **The rectangle sum of a polynomial table on the rectangle of the pole rows.** -/
theorem table_rectangle_bounded (P d Ld M J l S U K W H e T : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ d) (hLd : Γ ⊢[PRAAx] le one Ld)
    (cap : Γ ⊢[PRAAx] diskCap P (two*Ld) one M one) (hS : Γ ⊢[PRAAx] le one S)
    (hT : Γ ⊢[PRAAx] le one T)
    (hc : Γ ⊢[PRAAx] bounded (centered J l S zero U) K S)
    (hhalf : Γ ⊢[PRAAx] le two (Ld*S))
    (room : Γ ⊢[PRAAx] le (K+(W+H)) (Ld*S))
    (pay : Γ ⊢[PRAAx] le ((H*(W*(num 16*M)))*T) (e*(S*((Ld*S)*(Ld*S))))) :
    Γ ⊢[PRAAx] bounded (rectangle tableH tableV l zero (tableDatum P J zero S U) W H) e T := by
  have hden := denominator_positive Ld S hLd hS
  have small := retained_rectangle_small P d Ld M J l S U K W H hP hLd cap hS hc hhalf room
  have b₀ : Γ ⊢[PRAAx] bounded (rectangle tableH tableV zero zero (tableDatum P J l S U) W H)
      (H*(W*(num 16*M))) (S*((Ld*S)*(Ld*S))) :=
    (GaussianReconstructionRoots.distance_zero_iff _ _ _ hden).iffMp small
  exact bound_congr (table_rectangle_shift P J l S U W H hS).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hden hT pay b₀)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinWindow
