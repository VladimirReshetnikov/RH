import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinNonvanishing
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularSubstitution
import IPRADerivations.Foundations.PowerTactics

/-!
# The weighted window agrees with the model row on the four sides

The rectangle is the one of `ContourCountRoots` on the mesh refined by `A ≥ 1`; its nodes are
`z = centered J x (A·S) j (A·U)`, and a node lies on the contour when
`ContourJoinNodeClear.onContour A S L U x j` holds. The chart is `s = z − r0`
(`WeightedContourTables`).

The input from the `L`-function side is the agreement of a window table `Pw` with the reference
model in the chart (`WeightedContourNode.chartModel`), without weight, at the nodes of a side:

  `|chartModel K rb κ f r0 Ru Rt (z) − Pw(z)| ≤ ε/D`     for every node `z` of the side

(`chartAgreeH`, `chartAgreeV`: one universally quantified formula per side, of the same shape as
`ContourJoinAgreement.pointwiseH`, `pointwiseV` with the model `Σ_u − Σ_t` replaced by `Ψ`).

* `contour_node_bounded`: a node on the contour has modulus at most `2·Ld`, if the base point is
  at most `Kc/(A·S)` and `Kc + W + H ≤ Ld·A·S`.
* `node_window_distance`: at a node on the contour, the agreement within `ε/D` of `Pw` with the
  model gives `|(Σ_u − Σ_t)(z) − windowValue(z)| ≤ Mw·ε/D`, where `Mw` is the cap of the weight
  table on `|w| ≤ 2·Ld`. The three conditions `s ≠ 0`, `s ≠ 1`, `s ≠ β` at the node are derived
  (`ContourJoinNodeClear.node_clear`) from the positions of the chart points `r0`, `r0 + 1`, `rb`:
  each is outside the closed rectangle or strictly inside it (`rb`: outside).
* `side_agreement_h`, `side_agreement_v`: a side all of whose nodes are on the contour.
* `bottom_agreement`, `top_agreement`, `right_agreement`, `left_agreement`: the four formulas
  `ContourCountAgreement.nodesAgree` between the model rows and the rows of the weighted window
  (`WeightedContourRows.windowH`, `windowV`), within `Mw·ε/(D·A·S)`.

Hypotheses of the four agreements (none is proved here): `1 ≤ S`, `1 ≤ A`, `L ≤ 2S`, `1 ≤ D`, the
length of `Pw`, `f·(1/f) ≐ 1`, the positions of `r0`, `r0 + 1` (off the sides) and of `rb`
(crossing bit zero), the cap `Mw` of the weight table on `|w| ≤ 2·Ld`, the bound `Kc` of the base
point with `Kc + W + H ≤ Ld·A·S`, and the agreement `chartAgreeH`/`chartAgreeV` on the side.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourSides

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal qone bound_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open RetainedHorizontalContourGeometry (point centered subst_centered rowCount subst_rowCount)
open RetainedRightContourRootSum (contourStep)
open RetainedInteriorRootSquare (strictInterior)
open RetainedRegularSubstitution (subst_strictInterior)
open RetainedRectangleRootSelection (crossingBit subst_crossingBit)
open ContourCountRows (subst_meshData)
open ContourCountAgreement (nodesAgree)
open ContourWindowMesh (node_bounded)
open ContourWindowNodes (centered_node)
open ContourWindowRetained (horizontal_step_bounded vertical_step_bounded)
open ContourJoinTwoLists (leftOn widthOn heightOn datumOn)
open ContourJoinWindow (subst_tableDatum centered_index_congr)
open ContourJoinPoleTest (modelH modelV modelDatum)
open ContourJoinAgreement (modelValue)
open ContourJoinNodeClear (onContour node_clear)
open ContourJoinNonvanishing (bottom_on top_on right_on left_on left_le_right)
open WeightedContourTables (chartOne subst_chartOne weightTable subst_weightTable)
open WeightedContourNode (chartModel windowValue node_distance)
open WeightedContourRows (windowH windowV windowDatum subst_windowDatum horizontal_row_agrees
  vertical_row_agrees)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The agreement of the window with the model on a side -/

/-- The window table `Pw` is within `ε/D` of the reference model in the chart at the `m` nodes of
the horizontal side with first abscissa index `a` and ordinate index `b`. -/
def chartAgreeH (J S U K rb κ f r0 Ru Rt Pw a b m ε D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    distanceBounded
      (chartModel (Syn.shift K) (Syn.shift rb) (Syn.shift κ) (Syn.shift f) (Syn.shift r0)
        (Syn.shift Ru) (Syn.shift Rt)
        (centered (Syn.shift J) (Syn.shift a+var 0) (Syn.shift S) (Syn.shift b) (Syn.shift U)))
      (evaluate (Syn.shift Pw)
        (centered (Syn.shift J) (Syn.shift a+var 0) (Syn.shift S) (Syn.shift b) (Syn.shift U)))
      (Syn.shift ε) (Syn.shift D))

/-- The window table `Pw` is within `ε/D` of the reference model in the chart at the `m` nodes of
the vertical side with first ordinate index `a` and abscissa index `b`. -/
def chartAgreeV (J S U K rb κ f r0 Ru Rt Pw a b m ε D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    distanceBounded
      (chartModel (Syn.shift K) (Syn.shift rb) (Syn.shift κ) (Syn.shift f) (Syn.shift r0)
        (Syn.shift Ru) (Syn.shift Rt)
        (centered (Syn.shift J) (Syn.shift b) (Syn.shift S) (Syn.shift a+var 0) (Syn.shift U)))
      (evaluate (Syn.shift Pw)
        (centered (Syn.shift J) (Syn.shift b) (Syn.shift S) (Syn.shift a+var 0) (Syn.shift U)))
      (Syn.shift ε) (Syn.shift D))

/-! ### One node on the contour -/

/-- A node on the contour lies in the disk `|z| ≤ 2·Ld`. -/
theorem contour_node_bounded (J S L U A Ld Kc x j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hc : Γ ⊢[PRAAx] bounded (centered J (leftOn A L) (A*S) zero (A*U)) Kc (A*S))
    (room : Γ ⊢[PRAAx] le (Kc+(widthOn A S L+heightOn A U)) (Ld*(A*S)))
    (on : Γ ⊢[PRAAx] onContour A S L U x j) :
    Γ ⊢[PRAAx] bounded (centered J x (A*S) j (A*U)) (two*Ld) one := by
  have hAS : Γ ⊢[PRAAx] le one (A*S) := positive_product _ _ hA hS
  have hx : Γ ⊢[PRAAx] le (A*L) x := on.andE₁.andE₁
  have hx2 : Γ ⊢[PRAAx] le x (two*(A*S)) := on.andE₁.andE₂.andE₁
  have hj : Γ ⊢[PRAAx] le j (two*(A*U)) := on.andE₁.andE₂.andE₂
  have ex : Γ ⊢[PRAAx] x ≐ A*L+monus x (A*L) := eq_add_of_le hx
  have eW : Γ ⊢[PRAAx] two*(A*S) ≐ A*L+rowCount (A*S) (A*L) :=
    eq_add_of_le (left_le_right A S L hL)
  have room' : Γ ⊢[PRAAx] le (Kc+(rowCount (A*S) (A*L)+two*(A*U))) (Ld*(A*S)) := room
  have nb := node_bounded (centered J (A*L) (A*S) zero (A*U)) (point one (A*S) zero zero)
    (contourStep (A*S)) (monus x (A*L)) j Kc one (A*S) hAS hc (horizontal_step_bounded (A*S) hAS)
    (vertical_step_bounded (A*S) hAS)
  have e := (centered_index_congr J (A*S) j (A*U) ex).eqTrans
    (centered_node J (A*L) (A*S) (A*U) (monus x (A*L)) j hAS)
  refine bounded_radius_mono _ _ _ _ _ hAS (le_refl _) ?_
    (bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) nb)
  ipra_le! with [room', ex, hx2, eW, hj]

/-- **The model row against the weighted window at a node on the contour.** -/
theorem node_window_distance (J S L U Ru Rt A Pw d K rb κ f r0 Ld Kc Mw x j ε D : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (av0 : Γ ⊢[PRAAx] (crossingBit J S L U r0 ≐ zero) ⋎ strictInterior J S L U r0)
    (av1 : Γ ⊢[PRAAx] (crossingBit J S L U (chartOne r0) ≐ zero) ⋎
      strictInterior J S L U (chartOne r0))
    (miss : Γ ⊢[PRAAx] crossingBit J S L U rb ≐ zero)
    (capW : Γ ⊢[PRAAx] diskCap (weightTable f r0) (two*Ld) one Mw one)
    (hc : Γ ⊢[PRAAx] bounded (centered J (leftOn A L) (A*S) zero (A*U)) Kc (A*S))
    (room : Γ ⊢[PRAAx] le (Kc+(widthOn A S L+heightOn A U)) (Ld*(A*S)))
    (on : Γ ⊢[PRAAx] onContour A S L U x j)
    (h : Γ ⊢[PRAAx] distanceBounded (chartModel K rb κ f r0 Ru Rt (centered J x (A*S) j (A*U)))
      (evaluate Pw (centered J x (A*S) j (A*U))) ε D) :
    Γ ⊢[PRAAx] distanceBounded (modelValue Ru Rt (centered J x (A*S) j (A*U)))
      (windowValue Pw d K rb κ f r0 (centered J x (A*S) j (A*U))) (Mw*ε) D :=
  node_distance Pw d K rb κ f r0 Ru Rt (centered J x (A*S) j (A*U)) Mw ε D hP hf
    (node_clear J S L U r0 A x j hS hA av0 on)
    (node_clear J S L U (chartOne r0) A x j hS hA av1 on)
    (node_clear J S L U rb A x j hS hA (.orI₁ miss) on) hD
    (disk_cap_at _ _ _ _ _ _ capW (contour_node_bounded J S L U A Ld Kc x j hS hA hL hc room on)) h

/-! ### A side -/

/-- A horizontal side all of whose nodes are on the contour. -/
theorem side_agreement_h (J S L U Ru Rt A Pw d K rb κ f r0 Ld Kc Mw a b m ε D : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (av0 : Γ ⊢[PRAAx] (crossingBit J S L U r0 ≐ zero) ⋎ strictInterior J S L U r0)
    (av1 : Γ ⊢[PRAAx] (crossingBit J S L U (chartOne r0) ≐ zero) ⋎
      strictInterior J S L U (chartOne r0))
    (miss : Γ ⊢[PRAAx] crossingBit J S L U rb ≐ zero)
    (capW : Γ ⊢[PRAAx] diskCap (weightTable f r0) (two*Ld) one Mw one)
    (hc : Γ ⊢[PRAAx] bounded (centered J (leftOn A L) (A*S) zero (A*U)) Kc (A*S))
    (room : Γ ⊢[PRAAx] le (Kc+(widthOn A S L+heightOn A U)) (Ld*(A*S)))
    (on : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      onContour (Syn.shift A) (Syn.shift S) (Syn.shift L) (Syn.shift U) (Syn.shift a+var 0)
        (Syn.shift b)))
    (h : Γ ⊢[PRAAx] chartAgreeH J (A*S) (A*U) K rb κ f r0 Ru Rt Pw a b m ε D) :
    Γ ⊢[PRAAx] nodesAgree modelH windowH a b (modelDatum J S U Ru Rt A)
      (windowDatum Pw d K rb κ f r0 J (A*S) (A*U)) m (Mw*ε) (D*(A*S)) := by
  unfold nodesAgree
  ipra_enter [hi] with [hS, hA, hL, hD, hP, hf, av0, av1, miss, capW, hc, room] using
    [PTm.subst_mul, PTm.subst_add, subst_tableDatum, subst_pairT, subst_meshData, subst_length,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, modelDatum, datumOn,
      subst_windowDatum, subst_weightTable, subst_chartOne, subst_diskCap, subst_crossingBit,
      subst_strictInterior, subst_centered, subst_rowCount]
  refine horizontal_row_agrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (positive_product _ _ hA hS) hD
    (node_window_distance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS hA hL hD hP hf av0 av1 miss
      capW hc room (Prf.impE on.allOpen.wk hi) ?_)
  simpa only [Syn.shift, PTm.subst_mul] using Prf.impE h.allOpen.wk hi

/-- A vertical side all of whose nodes are on the contour. -/
theorem side_agreement_v (J S L U Ru Rt A Pw d K rb κ f r0 Ld Kc Mw a b m ε D : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (av0 : Γ ⊢[PRAAx] (crossingBit J S L U r0 ≐ zero) ⋎ strictInterior J S L U r0)
    (av1 : Γ ⊢[PRAAx] (crossingBit J S L U (chartOne r0) ≐ zero) ⋎
      strictInterior J S L U (chartOne r0))
    (miss : Γ ⊢[PRAAx] crossingBit J S L U rb ≐ zero)
    (capW : Γ ⊢[PRAAx] diskCap (weightTable f r0) (two*Ld) one Mw one)
    (hc : Γ ⊢[PRAAx] bounded (centered J (leftOn A L) (A*S) zero (A*U)) Kc (A*S))
    (room : Γ ⊢[PRAAx] le (Kc+(widthOn A S L+heightOn A U)) (Ld*(A*S)))
    (on : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      onContour (Syn.shift A) (Syn.shift S) (Syn.shift L) (Syn.shift U) (Syn.shift b)
        (Syn.shift a+var 0)))
    (h : Γ ⊢[PRAAx] chartAgreeV J (A*S) (A*U) K rb κ f r0 Ru Rt Pw a b m ε D) :
    Γ ⊢[PRAAx] nodesAgree modelV windowV a b (modelDatum J S U Ru Rt A)
      (windowDatum Pw d K rb κ f r0 J (A*S) (A*U)) m (Mw*ε) (D*(A*S)) := by
  unfold nodesAgree
  ipra_enter [hi] with [hS, hA, hL, hD, hP, hf, av0, av1, miss, capW, hc, room] using
    [PTm.subst_mul, PTm.subst_add, subst_tableDatum, subst_pairT, subst_meshData, subst_length,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, modelDatum, datumOn,
      subst_windowDatum, subst_weightTable, subst_chartOne, subst_diskCap, subst_crossingBit,
      subst_strictInterior, subst_centered, subst_rowCount]
  refine vertical_row_agrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (positive_product _ _ hA hS) hD
    (node_window_distance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS hA hL hD hP hf av0 av1 miss
      capW hc room (Prf.impE on.allOpen.wk hi) ?_)
  simpa only [Syn.shift, PTm.subst_mul] using Prf.impE h.allOpen.wk hi

/-! ### The four sides of the rectangle -/

section Sides

variable (J S L U Ru Rt A Pw d K rb κ f r0 Ld Kc Mw ε D : PTm n)
  (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hL : Γ ⊢[PRAAx] le L (two*S))
  (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
  (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
  (av0 : Γ ⊢[PRAAx] (crossingBit J S L U r0 ≐ zero) ⋎ strictInterior J S L U r0)
  (av1 : Γ ⊢[PRAAx] (crossingBit J S L U (chartOne r0) ≐ zero) ⋎
    strictInterior J S L U (chartOne r0))
  (miss : Γ ⊢[PRAAx] crossingBit J S L U rb ≐ zero)
  (capW : Γ ⊢[PRAAx] diskCap (weightTable f r0) (two*Ld) one Mw one)
  (hc : Γ ⊢[PRAAx] bounded (centered J (leftOn A L) (A*S) zero (A*U)) Kc (A*S))
  (room : Γ ⊢[PRAAx] le (Kc+(widthOn A S L+heightOn A U)) (Ld*(A*S)))

include hS hA hL hD hP hf av0 av1 miss capW hc room

/-- The bottom side. -/
theorem bottom_agreement
    (h : Γ ⊢[PRAAx] chartAgreeH J (A*S) (A*U) K rb κ f r0 Ru Rt Pw (leftOn A L) zero
      (widthOn A S L) ε D) :
    Γ ⊢[PRAAx] nodesAgree modelH windowH (leftOn A L) zero (modelDatum J S U Ru Rt A)
      (windowDatum Pw d K rb κ f r0 J (A*S) (A*U)) (widthOn A S L) (Mw*ε) (D*(A*S)) := by
  refine side_agreement_h J S L U Ru Rt A Pw d K rb κ f r0 Ld Kc Mw (leftOn A L) zero
    (widthOn A S L) ε D hS hA hL hD hP hf av0 av1 miss capW hc room ?_ h
  ipra_enter [live] using [subst_rowCount, PTm.subst_mul, ConciseIPRA.PTm.subst_zero]
  exact bottom_on _ _ _ _ _ live

/-- The top side. -/
theorem top_agreement
    (h : Γ ⊢[PRAAx] chartAgreeH J (A*S) (A*U) K rb κ f r0 Ru Rt Pw (leftOn A L)
      (zero+heightOn A U) (widthOn A S L) ε D) :
    Γ ⊢[PRAAx] nodesAgree modelH windowH (leftOn A L) (zero+heightOn A U)
      (modelDatum J S U Ru Rt A) (windowDatum Pw d K rb κ f r0 J (A*S) (A*U)) (widthOn A S L)
      (Mw*ε) (D*(A*S)) := by
  refine side_agreement_h J S L U Ru Rt A Pw d K rb κ f r0 Ld Kc Mw (leftOn A L)
    (zero+heightOn A U) (widthOn A S L) ε D hS hA hL hD hP hf av0 av1 miss capW hc room ?_ h
  ipra_enter [live] using [subst_rowCount, PTm.subst_mul, PTm.subst_add, two, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact top_on _ _ _ _ _ live

/-- The right side. -/
theorem right_agreement
    (h : Γ ⊢[PRAAx] chartAgreeV J (A*S) (A*U) K rb κ f r0 Ru Rt Pw zero
      (leftOn A L+widthOn A S L) (heightOn A U) ε D) :
    Γ ⊢[PRAAx] nodesAgree modelV windowV zero (leftOn A L+widthOn A S L)
      (modelDatum J S U Ru Rt A) (windowDatum Pw d K rb κ f r0 J (A*S) (A*U)) (heightOn A U)
      (Mw*ε) (D*(A*S)) := by
  refine side_agreement_v J S L U Ru Rt A Pw d K rb κ f r0 Ld Kc Mw zero
    (leftOn A L+widthOn A S L) (heightOn A U) ε D hS hA hL hD hP hf av0 av1 miss capW hc room ?_ h
  ipra_enter [live] with [hLA := left_le_right A S L hL] using [subst_rowCount, PTm.subst_mul,
    PTm.subst_add, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact right_on _ _ _ _ _ hLA live

/-- The left side. -/
theorem left_agreement
    (h : Γ ⊢[PRAAx] chartAgreeV J (A*S) (A*U) K rb κ f r0 Ru Rt Pw zero (leftOn A L)
      (heightOn A U) ε D) :
    Γ ⊢[PRAAx] nodesAgree modelV windowV zero (leftOn A L) (modelDatum J S U Ru Rt A)
      (windowDatum Pw d K rb κ f r0 J (A*S) (A*U)) (heightOn A U) (Mw*ε) (D*(A*S)) := by
  refine side_agreement_v J S L U Ru Rt A Pw d K rb κ f r0 Ld Kc Mw zero (leftOn A L)
    (heightOn A U) ε D hS hA hL hD hP hf av0 av1 miss capW hc room ?_ h
  ipra_enter [live] with [hLA := left_le_right A S L hL] using [PTm.subst_mul, two, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact left_on _ _ _ _ _ hLA live

end Sides

#print axioms bottom_agreement
#print axioms top_agreement
#print axioms right_agreement
#print axioms left_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourSides
