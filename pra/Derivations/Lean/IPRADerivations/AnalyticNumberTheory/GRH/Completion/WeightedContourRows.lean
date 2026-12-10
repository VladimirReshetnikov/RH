import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourExterior
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The rows of the weighted window

The window side of the contour test for the reference model is the row of

  `windowValue(z) = windowTable(z) − polyTable(z) − residue·(1/(z − rb))`

(`WeightedContourNode`): two polynomial tables and one pole. As sampled rows on the rectangle of
the pole rows (`ContourJoinDifference.differenceF`, `ContourJoinWindow.tableH`,
`RetainedInteriorWeightedPole.horizontalF`):

  `windowH = (tableH − tableH) − poleH`,   `windowV = (tableV − tableV) − poleV`,

with the datum `windowDatum Pw d K rb κ f r0 J S U`, the pair of the two table data and the datum
of the pole `rb` with the residue `residue K rb f r0`, on the mesh with scale `S` and half height
`U`.

* `window_horizontal_at`, `window_vertical_at`: the samples are `(1/S)·windowValue(z)` and
  `(i/S)·windowValue(z)` at the node `z = centered J x S j U`, for `S ≥ 1`.
* `window_rectangle_bounded`: if the rectangle sums of the two tables have norm at most `e₂/T` and
  `e₃/T` and the rectangle sum of the pole row has norm at most `1/T`, the rectangle sum of the
  window rows has norm at most `(e₂ + e₃ + 1)/T`.
* `horizontal_row_agrees`, `vertical_row_agrees`: at a node of the mesh refined by `A`, a distance
  `|(Σ_u − Σ_t)(z) − windowValue(z)| ≤ η/D` gives the distance `η/(D·A·S)` of the sample of the
  model row (`ContourJoinPoleTest.modelH`, `modelV`) from the sample of the window row.

Not proved here: the three bounds of `window_rectangle_bounded` and the distance at the node are
hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalReconstruction (evaluate_congr)
open GaussianReciprocalHorner (qmul_one_right)
open MetricTactics (bounded_difference_same)
open RetainedHorizontalContourGeometry (centered)
open RetainedRightContourRootSum (contourStep)
open RetainedInteriorWeightedPole (horizontalStep data subst_data)
open RetainedRectangleSubdivision (rectangle)
open ContourWindowRetained (horizontal_step_canonical vertical_step_canonical
  horizontal_step_bounded vertical_step_bounded)
open ContourJoinDifference (differenceF difference_at rectangle_difference)
open ContourJoinWindow (tableH tableV tableDatum subst_tableDatum table_horizontal_at
  table_vertical_at centered_index_congr)
open ContourJoinPoleTest (modelH modelV modelDatum)
open ContourJoinAgreement (modelValue model_horizontal_at model_vertical_at weighted_distance)
open WeightedContourTables (polyTable subst_polyTable)
open WeightedContourNode (residue subst_residue windowTable subst_windowTable windowValue)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rows of one pole with a residue. -/
abbrev poleH : PR 3 := RetainedInteriorWeightedPole.horizontalF
abbrev poleV : PR 3 := RetainedInteriorWeightedPole.verticalF

/-- The rows of the weighted window: two tables and one pole. -/
abbrev windowH : PR 3 := differenceF (differenceF tableH tableH) poleH
abbrev windowV : PR 3 := differenceF (differenceF tableV tableV) poleV

/-- The datum of the rows of the weighted window on the mesh with scale `S` and half height `U`. -/
def windowDatum (Pw d K rb κ f r0 J S U : PTm n) : PTm n :=
  pairT (pairT (tableDatum (windowTable Pw d f r0) J zero S U)
      (tableDatum (polyTable K rb κ f r0) J zero S U))
    (data J S U rb (residue K rb f r0))

ipra_subst windowDatum

/-! ### The samples -/

/-- The horizontal sample of a table with base index `0`. -/
theorem table_h (P J S U x j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] ap3 tableH x j (tableDatum P J zero S U) ≐
      qmul (horizontalStep S) (evaluate P (centered J x S j U)) :=
  (table_horizontal_at P J zero S U x j hS).eqTrans
    (qmul_congr (.eqRefl _) (evaluate_congr (.eqRefl P) (centered_index_congr J S j U (zero_add x))))

/-- The vertical sample of a table with base index `0`. -/
theorem table_v (P J S U x j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] ap3 tableV j x (tableDatum P J zero S U) ≐
      qmul (contourStep S) (evaluate P (centered J x S j U)) :=
  (table_vertical_at P J zero S U x j hS).eqTrans
    (qmul_congr (.eqRefl _) (evaluate_congr (.eqRefl P) (centered_index_congr J S j U (zero_add x))))

private theorem row_core (p T Q c u : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub (qmul p T) (qmul p Q)) (qmul (qmul p c) u) ≐
      qmul p (qsub (qsub T Q) (qmul c u)) := by ipra_gauss_eq

/-- The horizontal sample of the weighted window. -/
theorem window_horizontal_at (Pw d K rb κ f r0 J S U x j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] ap3 windowH x j (windowDatum Pw d K rb κ f r0 J S U) ≐
      qmul (horizontalStep S) (windowValue Pw d K rb κ f r0 (centered J x S j U)) := by
  unfold windowDatum windowValue
  exact (difference_at (differenceF tableH tableH) poleH x j _ _).eqTrans
    ((qsub_congr ((difference_at tableH tableH x j _ _).eqTrans
        (qsub_congr (table_h _ J S U x j hS) (table_h _ J S U x j hS)))
      (RetainedInteriorWeightedPole.horizontal_at x j J S U rb (residue K rb f r0))).eqTrans
      (row_core _ _ _ _ _))

/-- The vertical sample of the weighted window: the ordinate index is the first argument. -/
theorem window_vertical_at (Pw d K rb κ f r0 J S U x j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] ap3 windowV j x (windowDatum Pw d K rb κ f r0 J S U) ≐
      qmul (contourStep S) (windowValue Pw d K rb κ f r0 (centered J x S j U)) := by
  unfold windowDatum windowValue
  exact (difference_at (differenceF tableV tableV) poleV j x _ _).eqTrans
    ((qsub_congr ((difference_at tableV tableV j x _ _).eqTrans
        (qsub_congr (table_v _ J S U x j hS) (table_v _ J S U x j hS)))
      (RetainedInteriorWeightedPole.vertical_at x j J S U rb (residue K rb f r0))).eqTrans
      (row_core _ _ _ _ _))

/-! ### The rectangle sum -/

/-- **The rectangle sum of the weighted window** from the rectangle sums of its three parts. -/
theorem window_rectangle_bounded (Pw d K rb κ f r0 J S U l W H e₂ e₃ T : PTm n)
    (hT : Γ ⊢[PRAAx] le one T)
    (b1 : Γ ⊢[PRAAx] bounded
      (rectangle tableH tableV l zero (tableDatum (windowTable Pw d f r0) J zero S U) W H) e₂ T)
    (b2 : Γ ⊢[PRAAx] bounded
      (rectangle tableH tableV l zero (tableDatum (polyTable K rb κ f r0) J zero S U) W H) e₃ T)
    (b3 : Γ ⊢[PRAAx] bounded
      (rectangle poleH poleV l zero (data J S U rb (residue K rb f r0)) W H) one T) :
    Γ ⊢[PRAAx] bounded
      (rectangle windowH windowV l zero (windowDatum Pw d K rb κ f r0 J S U) W H) (e₂+e₃+one) T := by
  unfold windowDatum
  exact bound_congr ((rectangle_difference (differenceF tableH tableH) (differenceF tableV tableV)
      poleH poleV l zero _ _ W H).eqTrans
      (qsub_congr (rectangle_difference tableH tableV tableH tableV l zero _ _ W H)
        (.eqRefl _))).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_difference_same hT (bounded_difference_same hT b1 b2) b3)

/-! ### The agreement of the rows at one node -/

/-- The model row and the window row at one node of a horizontal side. -/
theorem horizontal_row_agrees (J S U Ru Rt A Pw d K rb κ f r0 x j η D : PTm n)
    (hAS : Γ ⊢[PRAAx] le one (A*S)) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (modelValue Ru Rt (centered J x (A*S) j (A*U)))
      (windowValue Pw d K rb κ f r0 (centered J x (A*S) j (A*U))) η D) :
    Γ ⊢[PRAAx] distanceBounded (ap3 modelH x j (modelDatum J S U Ru Rt A))
      (ap3 windowH x j (windowDatum Pw d K rb κ f r0 J (A*S) (A*U))) η (D*(A*S)) :=
  distance_congr
    ((model_horizontal_at J S U Ru Rt A x j).eqTrans
      (qmul_congr (qmul_one_right _ (horizontal_step_canonical (A*S) hAS)) (.eqRefl _))).eqSymm
    (window_horizontal_at Pw d K rb κ f r0 J (A*S) (A*U) x j hAS).eqSymm
    (.eqRefl _) (.eqRefl _)
    (weighted_distance (horizontalStep (A*S)) _ _ η D (A*S) hD hAS
      (horizontal_step_bounded (A*S) hAS) h)

/-- The model row and the window row at one node of a vertical side. -/
theorem vertical_row_agrees (J S U Ru Rt A Pw d K rb κ f r0 x j η D : PTm n)
    (hAS : Γ ⊢[PRAAx] le one (A*S)) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (modelValue Ru Rt (centered J x (A*S) j (A*U)))
      (windowValue Pw d K rb κ f r0 (centered J x (A*S) j (A*U))) η D) :
    Γ ⊢[PRAAx] distanceBounded (ap3 modelV j x (modelDatum J S U Ru Rt A))
      (ap3 windowV j x (windowDatum Pw d K rb κ f r0 J (A*S) (A*U))) η (D*(A*S)) :=
  distance_congr
    ((model_vertical_at J S U Ru Rt A x j).eqTrans
      (qmul_congr (qmul_one_right _ (vertical_step_canonical (A*S) hAS)) (.eqRefl _))).eqSymm
    (window_vertical_at Pw d K rb κ f r0 J (A*S) (A*U) x j hAS).eqSymm
    (.eqRefl _) (.eqRefl _)
    (weighted_distance (contourStep (A*S)) _ _ η D (A*S) hD hAS
      (vertical_step_bounded (A*S) hAS) h)

#print axioms window_horizontal_at
#print axioms window_vertical_at
#print axioms window_rectangle_bounded
#print axioms horizontal_row_agrees
#print axioms vertical_row_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourRows
