import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountContradiction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinDifference

/-!
# The rectangle count identity for two lists of roots on one mesh

`Ru` (untwisted) and `Rt` (twisted) are two lists of Gaussian rationals. The rectangle has the real
part between `L/S` and `2` and the imaginary part between `−U/S` and `U/S` in the chart anchored at
`J`, as in `ContourCountRoots`. Both lists are sampled on the same mesh, refined by

  `jointMesh F Ru Rt = F · ∏ rawDen Rt_i · ∏ rawDen Ru_i`,

which is the mesh `commonMesh (F · ∏ rawDen Rt_i) Ru` of the first list and, up to commutativity,
the mesh `commonMesh (F · ∏ rawDen Ru_i) Rt` of the second. With `A` the joint mesh, the rows of a
list `R` are `listF horizontalF`, `listF verticalF` with the datum
`datumOn J S U R A = pairT (length R) (meshData J (A·S) (A·U) R)`, on the rectangle with first
abscissa index `A·L`, ordinate index `0`, `widthOn A S L` cells wide and `heightOn A U` cells high.

* `list_rectangle_mesh_congr`: the rectangle sum of the row of a list depends on the mesh only
  through its value.
* `root_count_on_mesh`: `ContourCountRoots.rectangle_root_count` on a mesh `A` equal to
  `commonMesh F R`.
* `rectangle_two_list_count`: the rectangle sum of the difference row
  `Σ_i 1/(z − Ru_i) − Σ_i 1/(z − Rt_i)` (`ContourJoinDifference.differenceF`) on the joint mesh is
  within `(5·length Ru + 5·length Rt)/T` of
  `crossingCount Ru · fullTurn − crossingCount Rt · fullTurn`.
* `turn_gap`: `(N + (e+1)) · fullTurn − N · fullTurn = (e+1) · fullTurn`.
* `turn_gap_absurd`, `counts_differ_absurd`: if `Nu ≠ Nt`, a bound
  `|Nu · fullTurn − Nt · fullTurn| ≤ C/T` with `C < 6·T` derives every formula (the difference of
  two different numbers of full turns has norm at least `6`).

Hypotheses of `rectangle_two_list_count` (all explicit arguments; none is proved here): `1 ≤ S`,
`L ≤ 2S`, `U ≤ S · Rheight`, `1 ≤ F`, `1 ≤ T`; `offSides` and `capped` for each of the two lists,
with common bounds `H`, `Q`; and the costs of the single-pole folds
`minDegree H Q (perimeterBound Rheight) 1 T ≤ N`, `minMesh N (perimeterBound Rheight) 1 T ≤ F`,
`36 · T ≤ F`, `30 · T ≤ 2 ^ t`. The module does not prove that the two counts differ.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinTwoLists

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical qadd positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalNaturalScale (natScale natScale_add natScale_canonical natScale_congr)
open GaussianNamedDifference (difference_distance)
open GaussianCoefficientNameBounds (unit)
open RetainedRectangleSubdivision (rectangle rectangle_congr)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedInteriorWeightedPole (horizontalF verticalF)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedRectangleRootSelection (crossingCount)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open CharacterMachinFullTurnName (fullTurnName)
open ContourCountRows (listF meshData)
open ContourCountRoots (commonMesh offSides capped rectangle_root_count)
open ContourCountContradiction (lower_bounded_absurd count_turn_lower)
open ContourJoinDifference (differenceF rectangle_difference)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The common refinement of the mesh for two lists: `F` times the product of the raw denominators
of both lists. -/
abbrev jointMesh (F Ru Rt : PTm n) : PTm n := F*commonDenominator Rt*commonDenominator Ru

/-- The first abscissa index, the width and the height of the rectangle on the mesh `A`, and the
datum of the row of the list `R` on that mesh. -/
abbrev leftOn (A L : PTm n) : PTm n := A*L
abbrev widthOn (A S L : PTm n) : PTm n := rowCount (A*S) (A*L)
abbrev heightOn (A U : PTm n) : PTm n := two*(A*U)
abbrev datumOn (J S U R A : PTm n) : PTm n := pairT (length R) (meshData J (A*S) (A*U) R)

/-- The rectangle sum of the row of the list `R` on the mesh `A`. -/
abbrev listRectangle (J S L U R A : PTm n) : PTm n :=
  rectangle (listF horizontalF) (listF verticalF) (leftOn A L) zero (datumOn J S U R A)
    (widthOn A S L) (heightOn A U)

/-- The rectangle sum of the row of a list depends on the mesh only through its value. -/
theorem list_rectangle_mesh_congr (J S L U R : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] listRectangle J S L U R A ≐ listRectangle J S L U R B :=
  rectangle_congr (listF horizontalF) (listF verticalF) (congrMul h (.eqRefl L)) (.eqRefl zero)
    (Common.congrPairT (.eqRefl (length R))
      (Common.congrPairT (Common.congrPairT (Common.congrPairT (.eqRefl J) (congrMul h (.eqRefl S)))
        (congrMul h (.eqRefl U))) (.eqRefl R)))
    (congrMonus (congrMul (.eqRefl two) (congrMul h (.eqRefl S))) (congrMul h (.eqRefl L)))
    (congrMul (.eqRefl two) (congrMul h (.eqRefl U)))

/-- The count identity of one list on a mesh `A` equal to its common mesh. -/
theorem root_count_on_mesh (J S L U Rheight R F H Q N t z T A : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (off : Γ ⊢[PRAAx] offSides J S L U R) (caps : Γ ⊢[PRAAx] capped J S U R H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t))
    (hA : Γ ⊢[PRAAx] commonMesh F R ≐ A) :
    Γ ⊢[PRAAx] distanceBounded (listRectangle J S L U R A)
      (natScale (crossingCount J S L U R) (ap2 fullTurnName t z)) (num 5*length R) T :=
  distance_congr (list_rectangle_mesh_congr J S L U R hA) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (rectangle_root_count J S L U Rheight R F H Q N t z T hS hL hU hF hT off caps hN hM hm hp)

/-- A positive factor does not decrease the refinement. -/
theorem refinement_ge (F c : PTm n) (hc : Γ ⊢[PRAAx] le one c) : Γ ⊢[PRAAx] le F (F*c) :=
  le_congr (Common.mul_one_right F) (.eqRefl _) (mul_le_mul_left F hc)

/-- **The count identity for two lists on the joint mesh.** The rectangle sum of
`Σ_i 1/(z − Ru_i) − Σ_i 1/(z − Rt_i)` is within `(5·length Ru + 5·length Rt)/T` of the difference
of the two counts of full turns. -/
theorem rectangle_two_list_count (J S L U Rheight Ru Rt F H Q N t z T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (offU : Γ ⊢[PRAAx] offSides J S L U Ru) (offT : Γ ⊢[PRAAx] offSides J S L U Rt)
    (capsU : Γ ⊢[PRAAx] capped J S U Ru H Q) (capsT : Γ ⊢[PRAAx] capped J S U Rt H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded
      (rectangle (differenceF (listF horizontalF) (listF horizontalF))
        (differenceF (listF verticalF) (listF verticalF)) (leftOn (jointMesh F Ru Rt) L) zero
        (pairT (datumOn J S U Ru (jointMesh F Ru Rt)) (datumOn J S U Rt (jointMesh F Ru Rt)))
        (widthOn (jointMesh F Ru Rt) S L) (heightOn (jointMesh F Ru Rt) U))
      (qsub (natScale (crossingCount J S L U Ru) (ap2 fullTurnName t z))
        (natScale (crossingCount J S L U Rt) (ap2 fullTurnName t z)))
      (num 5*length Ru+num 5*length Rt) T := by
  have hcu := common_denominator_positive (Γ := Γ) Ru
  have hct := common_denominator_positive (Γ := Γ) Rt
  have u := root_count_on_mesh J S L U Rheight Ru (F*commonDenominator Rt) H Q N t z T
    (jointMesh F Ru Rt) hS hL hU (positive_product _ _ hF hct) hT offU capsU hN
    (le_trans hM (refinement_ge F _ hct)) (le_trans hm (refinement_ge F _ hct)) hp (.eqRefl _)
  have v := root_count_on_mesh J S L U Rheight Rt (F*commonDenominator Ru) H Q N t z T
    (jointMesh F Ru Rt) hS hL hU (positive_product _ _ hF hcu) hT offT capsT hN
    (le_trans hM (refinement_ge F _ hcu)) (le_trans hm (refinement_ge F _ hcu)) hp
    (show Γ ⊢[PRAAx] F*commonDenominator Ru*commonDenominator Rt ≐
      F*commonDenominator Rt*commonDenominator Ru from by ipra_ring)
  exact distance_congr (rectangle_difference (listF horizontalF) (listF verticalF) (listF horizontalF)
    (listF verticalF) _ zero _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ hT u v)

/-! ## Two different numbers of full turns -/

/-- A canonical summand added and removed. -/
theorem add_sub_cancel (a b : PTm n) (hb : Γ ⊢[PRAAx] canonical b) :
    Γ ⊢[PRAAx] qsub (qadd a b) a ≐ b := by
  ipra_gauss_eq with [hb]

/-- `(N + (e+1))` full turns minus `N` full turns are `e+1` full turns. -/
theorem turn_gap (N e q : PTm n) :
    Γ ⊢[PRAAx] qsub (natScale (N+(e+one)) q) (natScale N q) ≐ natScale (e+one) q :=
  (qsub_congr (natScale_add N (e+one) q) (.eqRefl _)).eqTrans
    (add_sub_cancel (natScale N q) (natScale (e+one) q) (natScale_canonical _ _))

/-- If `Nt < Nu`, the difference `Nu · fullTurn − Nt · fullTurn` has norm at least `6`, so a bound
`C/T` with `C < 6·T` on its norm is contradictory. -/
theorem turn_gap_absurd (Nu Nt t z C T : PTm n) (φ : Fm PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (gt : Γ ⊢[PRAAx] lt Nt Nu)
    (up : Γ ⊢[PRAAx] bounded (qsub (natScale Nu (ap2 fullTurnName t z))
      (natScale Nt (ap2 fullTurnName t z))) C T)
    (budget : Γ ⊢[PRAAx] lt C (num 6*T)) : Γ ⊢[PRAAx] φ := by
  have split : Γ ⊢[PRAAx] Nu ≐ Nt+(monus Nu (succ Nt)+one) :=
    (eq_add_of_le gt).eqTrans (by ipra_ring)
  have value := (qsub_congr (natScale_congr split (.eqRefl (ap2 fullTurnName t z))) (.eqRefl _)).eqTrans
    (turn_gap Nt (monus Nu (succ Nt)) (ap2 fullTurnName t z))
  have up' := bound_congr value (.eqRefl _) (.eqRefl _) up
  have far := count_turn_lower (Γ := Γ) (monus Nu (succ Nt)+one) t z
  exact lower_bounded_absurd _ ((monus Nu (succ Nt)+one)*num 6) (one*one) C T φ
    (positive_product one one (le_refl one) (le_refl one)) hT far up'
    (lt_of_lt_of_le (lt_congr (by ipra_ring) (.eqRefl _) budget)
      (le_of_eq_add (d := monus Nu (succ Nt)*num 6*T) (by ipra_ring)))

/-- If `Nu ≠ Nt`, a bound `C/T` with `C < 6·T` on the norm of
`Nu · fullTurn − Nt · fullTurn` is contradictory. -/
theorem counts_differ_absurd (Nu Nt t z C T : PTm n) (φ : Fm PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (differ : Γ ⊢[PRAAx] neg (Nu ≐ Nt))
    (up : Γ ⊢[PRAAx] bounded (qsub (natScale Nu (ap2 fullTurnName t z))
      (natScale Nt (ap2 fullTurnName t z))) C T)
    (budget : Γ ⊢[PRAAx] lt C (num 6*T)) : Γ ⊢[PRAAx] φ := by
  refine .orE (Order.lt_or_gt_of_ne differ) ?_ ?_
  · have back : lt Nu Nt :: Γ ⊢[PRAAx] distanceBounded (natScale Nt (ap2 fullTurnName t z))
        (natScale Nu (ap2 fullTurnName t z)) C T :=
      distance_symmetric (natScale Nu (ap2 fullTurnName t z)) (natScale Nt (ap2 fullTurnName t z)) C T
        hT.wk up.wk
    exact turn_gap_absurd Nt Nu t z C T φ hT.wk Prf.hyp0 back budget.wk
  · exact turn_gap_absurd Nu Nt t z C T φ hT.wk Prf.hyp0 up.wk budget.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinTwoLists
