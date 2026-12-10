import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinPoleTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountLogDerivative
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-!
# The pole contradiction from a pointwise agreement at the nodes

`ContourJoinPoleTest.contour_pole_contradiction` compares the samples of the model rows and of the
window rows, which carry the mesh weight `1/(A·S)` of the side. This module states the agreement
without the weight, as a bound on the values at the nodes:

  `|(Σ_i 1/(z − Ru_i) − Σ_i 1/(z − Rt_i)) − Pw(z)| ≤ ε/D`    for every node `z` of a side

(`pointwiseH`, `pointwiseV`, one object-level universally quantified formula per side, with
`Σ_i 1/(z − R_i) = GaussianRationalRootLogDerivative.rootSum R (length R) z`).

* `model_horizontal_at`, `model_vertical_at`: the sample of the model row at a node `z` is the mesh
  weight times `Σ_i 1/(z − Ru_i) − Σ_i 1/(z − Rt_i)`.
* `weighted_distance`: `|p| ≤ 1/S` and `|V − E| ≤ ε/D` give `|p·V − p·E| ≤ ε/(D·S)`.
* `horizontal_agreement`, `vertical_agreement`: a pointwise agreement within `ε/D` on a side gives
  the agreement of the rows within `ε/(D·A·S)` (`ContourCountAgreement.nodesAgree`).
* `width_scale`: the width of the rectangle on the mesh `A` is `A` times its width on the mesh `1`.
* `perimeter_payment`: `ε·2((2S − L) + 2U)·T ≤ δ·D·S` gives the perimeter payment on every mesh.
* `contour_pole_contradiction_pointwise`: the contradiction of `ContourJoinPoleTest` from the four
  pointwise agreements and the mesh-free perimeter payment
  `ε · 2(rowCount S L + 2U) · T ≤ δ · D · S`, that is `(ε/D) · perimeter ≤ δ/T`.

Hypotheses of `contour_pole_contradiction_pointwise`: those of
`ContourJoinPoleTest.contour_pole_contradiction` with the four formulas `nodesAgree` replaced by
`pointwiseH`, `pointwiseV` and the perimeter payment replaced by its mesh-free form. Nothing in
that list is proved here; in particular the pointwise agreement of a window germ with the model at
the nodes of the contour remains the input from the `L`-function side.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (qone bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalReconstruction (evaluate_congr)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianCoefficientNameBounds (unit)
open FinitePolePilotChain (diskCap)
open RetainedHorizontalContourGeometry (centered rowCount)
open RetainedRightContourRootSum (contourStep)
open RetainedInteriorWeightedPole (horizontalF verticalF horizontalStep)
open RetainedRectangleRootSelection (crossingCount)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open ContourCountRows (listF subst_meshData)
open ContourCountRoots (offSides capped)
open ContourCountAgreement (nodesAgree)
open ContourCountLogDerivative (horizontal_list_node vertical_list_node)
open ContourWindowRetained (horizontal_step_canonical vertical_step_canonical horizontal_step_bounded
  vertical_step_bounded)
open ContourJoinDifference (difference_at)
open ContourJoinTwoLists (jointMesh leftOn widthOn heightOn datumOn)
open ContourJoinWindow (tableH tableV tableDatum subst_tableDatum table_horizontal_at table_vertical_at
  centered_index_congr)
open ContourJoinPoleTest (modelH modelV modelDatum joint_mesh_positive contour_pole_contradiction)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The value of the model at the point `z`. -/
abbrev modelValue (Ru Rt z : PTm n) : PTm n :=
  qsub (rootSum Ru (length Ru) z) (rootSum Rt (length Rt) z)

/-- The model and the table `Pw` agree within `ε/D` at the `m` nodes of the horizontal side with
first abscissa index `a` and ordinate index `b`. -/
def pointwiseH (J S U Ru Rt Pw a b m ε D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    distanceBounded
      (modelValue (Syn.shift Ru) (Syn.shift Rt)
        (centered (Syn.shift J) (Syn.shift a+var 0) (Syn.shift S) (Syn.shift b) (Syn.shift U)))
      (evaluate (Syn.shift Pw)
        (centered (Syn.shift J) (Syn.shift a+var 0) (Syn.shift S) (Syn.shift b) (Syn.shift U)))
      (Syn.shift ε) (Syn.shift D))

/-- The model and the table `Pw` agree within `ε/D` at the `m` nodes of the vertical side with
first ordinate index `a` and abscissa index `b`. -/
def pointwiseV (J S U Ru Rt Pw a b m ε D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    distanceBounded
      (modelValue (Syn.shift Ru) (Syn.shift Rt)
        (centered (Syn.shift J) (Syn.shift b) (Syn.shift S) (Syn.shift a+var 0) (Syn.shift U)))
      (evaluate (Syn.shift Pw)
        (centered (Syn.shift J) (Syn.shift b) (Syn.shift S) (Syn.shift a+var 0) (Syn.shift U)))
      (Syn.shift ε) (Syn.shift D))

/-- The horizontal sample of the model row. -/
theorem model_horizontal_at (J S U Ru Rt A x j : PTm n) :
    Γ ⊢[PRAAx] ap3 modelH x j (modelDatum J S U Ru Rt A) ≐
      qmul (qmul (horizontalStep (A*S)) qone) (modelValue Ru Rt (centered J x (A*S) j (A*U))) :=
  (difference_at (listF horizontalF) (listF horizontalF) x j (datumOn J S U Ru A)
    (datumOn J S U Rt A)).eqTrans
    ((qsub_congr (horizontal_list_node J (A*S) (A*U) Ru (length Ru) x j)
      (horizontal_list_node J (A*S) (A*U) Rt (length Rt) x j)).eqTrans
      (multiplication_difference _ _ _))

/-- The vertical sample of the model row: the ordinate index is the first argument. -/
theorem model_vertical_at (J S U Ru Rt A x j : PTm n) :
    Γ ⊢[PRAAx] ap3 modelV j x (modelDatum J S U Ru Rt A) ≐
      qmul (qmul (contourStep (A*S)) qone) (modelValue Ru Rt (centered J x (A*S) j (A*U))) :=
  (difference_at (listF verticalF) (listF verticalF) j x (datumOn J S U Ru A)
    (datumOn J S U Rt A)).eqTrans
    ((qsub_congr (vertical_list_node J (A*S) (A*U) Ru (length Ru) x j)
      (vertical_list_node J (A*S) (A*U) Rt (length Rt) x j)).eqTrans
      (multiplication_difference _ _ _))

/-- A weight of modulus at most `1/S` divides the distance by `S`. -/
theorem weighted_distance (p V E ε D S : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hS : Γ ⊢[PRAAx] le one S) (hp : Γ ⊢[PRAAx] bounded p one S)
    (h : Γ ⊢[PRAAx] distanceBounded V E ε D) :
    Γ ⊢[PRAAx] distanceBounded (qmul p V) (qmul p E) ε (D*S) :=
  bound_congr (multiplication_difference p V E).eqSymm (one_mul ε) (mul_comm S D)
    (bounded_product p (qsub V E) one S ε D hS hD hp h)

/-- The agreement of the two rows at one node of a horizontal side. -/
theorem horizontal_node_agrees (J S U Ru Rt A Pw x j ε D : PTm n) (hAS : Γ ⊢[PRAAx] le one (A*S))
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (modelValue Ru Rt (centered J x (A*S) j (A*U)))
      (evaluate Pw (centered J x (A*S) j (A*U))) ε D) :
    Γ ⊢[PRAAx] distanceBounded (ap3 modelH x j (modelDatum J S U Ru Rt A))
      (ap3 tableH x j (tableDatum Pw J zero (A*S) (A*U))) ε (D*(A*S)) := by
  have hw : Γ ⊢[PRAAx] qmul (horizontalStep (A*S)) qone ≐ horizontalStep (A*S) :=
    qmul_one_right _ (horizontal_step_canonical (A*S) hAS)
  have m := (model_horizontal_at (Γ := Γ) J S U Ru Rt A x j).eqTrans (qmul_congr hw (.eqRefl _))
  have tb := (table_horizontal_at (Γ := Γ) Pw J zero (A*S) (A*U) x j hAS).eqTrans
    (qmul_congr (.eqRefl _) (evaluate_congr (.eqRefl Pw)
      (centered_index_congr J (A*S) j (A*U) (zero_add x))))
  exact distance_congr m.eqSymm tb.eqSymm (.eqRefl _) (.eqRefl _)
    (weighted_distance (horizontalStep (A*S)) _ _ ε D (A*S) hD hAS (horizontal_step_bounded (A*S) hAS) h)

/-- The agreement of the two rows at one node of a vertical side. -/
theorem vertical_node_agrees (J S U Ru Rt A Pw x j ε D : PTm n) (hAS : Γ ⊢[PRAAx] le one (A*S))
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (modelValue Ru Rt (centered J x (A*S) j (A*U)))
      (evaluate Pw (centered J x (A*S) j (A*U))) ε D) :
    Γ ⊢[PRAAx] distanceBounded (ap3 modelV j x (modelDatum J S U Ru Rt A))
      (ap3 tableV j x (tableDatum Pw J zero (A*S) (A*U))) ε (D*(A*S)) := by
  have hw : Γ ⊢[PRAAx] qmul (contourStep (A*S)) qone ≐ contourStep (A*S) :=
    qmul_one_right _ (vertical_step_canonical (A*S) hAS)
  have m := (model_vertical_at (Γ := Γ) J S U Ru Rt A x j).eqTrans (qmul_congr hw (.eqRefl _))
  have tb := (table_vertical_at (Γ := Γ) Pw J zero (A*S) (A*U) x j hAS).eqTrans
    (qmul_congr (.eqRefl _) (evaluate_congr (.eqRefl Pw)
      (centered_index_congr J (A*S) j (A*U) (zero_add x))))
  exact distance_congr m.eqSymm tb.eqSymm (.eqRefl _) (.eqRefl _)
    (weighted_distance (contourStep (A*S)) _ _ ε D (A*S) hD hAS (vertical_step_bounded (A*S) hAS) h)

/-- A pointwise agreement on a horizontal side gives the agreement of the rows. -/
theorem horizontal_agreement (J S U Ru Rt A Pw a b m ε D : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] pointwiseH J (A*S) (A*U) Ru Rt Pw a b m ε D) :
    Γ ⊢[PRAAx] nodesAgree modelH tableH a b (modelDatum J S U Ru Rt A)
      (tableDatum Pw J zero (A*S) (A*U)) m ε (D*(A*S)) := by
  refine .allI (.impI ?_)
  let s (y : PTm n) : PTm (n+1) := Syn.shift y
  let i : PTm (n+1) := var 0
  let Δ := lt i (s m) :: Γ.map Fm.shift
  have hA' : Δ ⊢[PRAAx] le one (s A) := (Order.shift_one_le hA).wk
  have hS' : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have hD' : Δ ⊢[PRAAx] le one (s D) := (Order.shift_one_le hD).wk
  have raw := Prf.impE h.allOpen.wk (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s m))
  have here : Δ ⊢[PRAAx] distanceBounded
      (modelValue (s Ru) (s Rt) (centered (s J) (s a+i) (s A*s S) (s b) (s A*s U)))
      (evaluate (s Pw) (centered (s J) (s a+i) (s A*s S) (s b) (s A*s U))) (s ε) (s D) := by
    simpa only [s, i, Δ, Syn.shift, PTm.subst_mul] using raw
  simpa only [s, i, Δ, Syn.shift, PTm.subst_mul, subst_tableDatum, subst_pairT, subst_meshData,
    subst_length, ConciseIPRA.PTm.subst_zero, modelDatum, datumOn] using
    horizontal_node_agrees (Γ := Δ) (s J) (s S) (s U) (s Ru) (s Rt) (s A) (s Pw) (s a+i) (s b) (s ε)
      (s D) (positive_product _ _ hA' hS') hD' here

/-- A pointwise agreement on a vertical side gives the agreement of the rows. -/
theorem vertical_agreement (J S U Ru Rt A Pw a b m ε D : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] pointwiseV J (A*S) (A*U) Ru Rt Pw a b m ε D) :
    Γ ⊢[PRAAx] nodesAgree modelV tableV a b (modelDatum J S U Ru Rt A)
      (tableDatum Pw J zero (A*S) (A*U)) m ε (D*(A*S)) := by
  refine .allI (.impI ?_)
  let s (y : PTm n) : PTm (n+1) := Syn.shift y
  let i : PTm (n+1) := var 0
  let Δ := lt i (s m) :: Γ.map Fm.shift
  have hA' : Δ ⊢[PRAAx] le one (s A) := (Order.shift_one_le hA).wk
  have hS' : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have hD' : Δ ⊢[PRAAx] le one (s D) := (Order.shift_one_le hD).wk
  have raw := Prf.impE h.allOpen.wk (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s m))
  have here : Δ ⊢[PRAAx] distanceBounded
      (modelValue (s Ru) (s Rt) (centered (s J) (s b) (s A*s S) (s a+i) (s A*s U)))
      (evaluate (s Pw) (centered (s J) (s b) (s A*s S) (s a+i) (s A*s U))) (s ε) (s D) := by
    simpa only [s, i, Δ, Syn.shift, PTm.subst_mul] using raw
  simpa only [s, i, Δ, Syn.shift, PTm.subst_mul, subst_tableDatum, subst_pairT, subst_meshData,
    subst_length, ConciseIPRA.PTm.subst_zero, modelDatum, datumOn] using
    vertical_node_agrees (Γ := Δ) (s J) (s S) (s U) (s Ru) (s Rt) (s A) (s Pw) (s b) (s a+i) (s ε)
      (s D) (positive_product _ _ hA' hS') hD' here

/-! ## The perimeter payment -/

/-- The width of the rectangle on the mesh `A` is `A` times the width on the mesh `1`. -/
theorem width_scale (A S L : PTm n) (hL : Γ ⊢[PRAAx] le L (two*S)) :
    Γ ⊢[PRAAx] widthOn A S L ≐ A*rowCount S L := by
  have e : Γ ⊢[PRAAx] two*S ≐ L+monus (two*S) L := eq_add_of_le hL
  have split : Γ ⊢[PRAAx] two*(A*S) ≐ A*monus (two*S) L+A*L :=
    (by ipra_ring : Γ ⊢[PRAAx] two*(A*S) ≐ A*(two*S)).eqTrans
      ((congrMul (.eqRefl A) e).eqTrans (by ipra_ring))
  exact (congrMonus split (zero_add (A*L)).eqSymm).eqTrans
    ((monus_add_add (A*monus (two*S) L) zero (A*L)).eqTrans (monus_zero _))

/-- The perimeter payment on the mesh `A` from its mesh-free form. -/
theorem perimeter_payment (A S L U ε D δ T : PTm n) (hL : Γ ⊢[PRAAx] le L (two*S))
    (h : Γ ⊢[PRAAx] le ((ε*(two*(rowCount S L+two*U)))*T) (δ*(D*S))) :
    Γ ⊢[PRAAx] le ((ε*(two*(widthOn A S L+heightOn A U)))*T) (δ*(D*(A*S))) := by
  have lhs : Γ ⊢[PRAAx] A*((ε*(two*(rowCount S L+two*U)))*T) ≐
      (ε*(two*(widthOn A S L+heightOn A U)))*T :=
    (by ipra_ring : Γ ⊢[PRAAx] A*((ε*(two*(rowCount S L+two*U)))*T) ≐
      (ε*(two*(A*rowCount S L+two*(A*U))))*T).eqTrans
      (congrMul (congrMul (.eqRefl ε) (congrMul (.eqRefl two)
        (congrAdd (width_scale A S L hL).eqSymm (.eqRefl _)))) (.eqRefl T))
  exact le_congr lhs (by ipra_ring) (mul_le_mul_left A h)

/-- **The pole contradiction in contour form, from a pointwise agreement.** Two lists of roots with
different numbers of entries inside the rectangle, and a polynomial window germ `Pw` with
`|(Σ_u 1/(z − r) − Σ_t 1/(z − r)) − Pw(z)| ≤ ε/D` at the nodes of the contour, are contradictory
when the errors are below `6`. -/
theorem contour_pole_contradiction_pointwise
    (J S L U Rheight Ru Rt F H Q N t z T Pw d Ld M K e₂ ε D δ : PTm n) (φ : Fm PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (offU : Γ ⊢[PRAAx] offSides J S L U Ru) (offT : Γ ⊢[PRAAx] offSides J S L U Rt)
    (capsU : Γ ⊢[PRAAx] capped J S U Ru H Q) (capsT : Γ ⊢[PRAAx] capped J S U Rt H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t))
    (differ : Γ ⊢[PRAAx] neg (crossingCount J S L U Ru ≐ crossingCount J S L U Rt))
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d) (hLd : Γ ⊢[PRAAx] le one Ld)
    (cap : Γ ⊢[PRAAx] diskCap Pw (two*Ld) one M one)
    (hc : Γ ⊢[PRAAx] bounded (centered J (leftOn (jointMesh F Ru Rt) L) (jointMesh F Ru Rt*S) zero
      (jointMesh F Ru Rt*U)) K (jointMesh F Ru Rt*S))
    (hhalf : Γ ⊢[PRAAx] le two (Ld*(jointMesh F Ru Rt*S)))
    (room : Γ ⊢[PRAAx] le (K+(widthOn (jointMesh F Ru Rt) S L+heightOn (jointMesh F Ru Rt) U))
      (Ld*(jointMesh F Ru Rt*S)))
    (pay : Γ ⊢[PRAAx] le
      ((heightOn (jointMesh F Ru Rt) U*(widthOn (jointMesh F Ru Rt) S L*(num 16*M)))*T)
      (e₂*((jointMesh F Ru Rt*S)*((Ld*(jointMesh F Ru Rt*S))*(Ld*(jointMesh F Ru Rt*S))))))
    (hD : Γ ⊢[PRAAx] le one D)
    (bottom : Γ ⊢[PRAAx] pointwiseH J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) Ru Rt Pw
      (leftOn (jointMesh F Ru Rt) L) zero (widthOn (jointMesh F Ru Rt) S L) ε D)
    (top : Γ ⊢[PRAAx] pointwiseH J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) Ru Rt Pw
      (leftOn (jointMesh F Ru Rt) L) (zero+heightOn (jointMesh F Ru Rt) U)
      (widthOn (jointMesh F Ru Rt) S L) ε D)
    (right : Γ ⊢[PRAAx] pointwiseV J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) Ru Rt Pw zero
      (leftOn (jointMesh F Ru Rt) L+widthOn (jointMesh F Ru Rt) S L)
      (heightOn (jointMesh F Ru Rt) U) ε D)
    (left : Γ ⊢[PRAAx] pointwiseV J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) Ru Rt Pw zero
      (leftOn (jointMesh F Ru Rt) L) (heightOn (jointMesh F Ru Rt) U) ε D)
    (perimeter : Γ ⊢[PRAAx] le ((ε*(two*(rowCount S L+two*U)))*T) (δ*(D*S)))
    (budget : Γ ⊢[PRAAx] lt (num 5*length Ru+num 5*length Rt+δ+e₂) (num 6*T)) :
    Γ ⊢[PRAAx] φ := by
  have hA := joint_mesh_positive (Γ := Γ) F Ru Rt hF
  exact contour_pole_contradiction J S L U Rheight Ru Rt F H Q N t z T Pw d Ld M K e₂ ε
    (D*(jointMesh F Ru Rt*S)) δ φ hS hL hU hF hT offU offT capsU capsT hN hM hm hp differ hP hLd cap
    hc hhalf room pay (positive_product _ _ hD (positive_product _ _ hA hS))
    (horizontal_agreement J S U Ru Rt (jointMesh F Ru Rt) Pw _ _ _ ε D hA hS hD bottom)
    (horizontal_agreement J S U Ru Rt (jointMesh F Ru Rt) Pw _ _ _ ε D hA hS hD top)
    (vertical_agreement J S U Ru Rt (jointMesh F Ru Rt) Pw _ _ _ ε D hA hS hD right)
    (vertical_agreement J S U Ru Rt (jointMesh F Ru Rt) Pw _ _ _ ε D hA hS hD left)
    (perimeter_payment (jointMesh F Ru Rt) S L U ε D δ T hL perimeter) budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinAgreement
