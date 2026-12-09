import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SideMarksOffSides

/-!
# The rectangle count identity at the selected sides

`ContourCountRoots.rectangle_root_count` counts the entries of a list `R` of Gaussian rationals
inside the rectangle `[L/S, 2] × [−U/S, U/S]` and needs `offSides J S L U R`: no entry on a side.
Here the left numerator and the height numerator are the ones selected by the bounded searches of
`SideMarksLines`,

    L' = leftSide J S L R ∈ {L, …, L + length R},    U' = heightSide S U R ∈ {U, …, U + length R},

for which `SideMarksOffSides.off_sides_of_mark` gives `offSides`.

* `cap_mono`, `capped_of_le`: `RetainedPoleStripGeometry.cap J S U r` is monotone in `U`, so a pair
  `H`, `Q` that caps the list at a half-height caps it at every smaller one.
* `marked_root_count`: the rectangle sum of `Σ_{i < length R} 1/(z − R_i)` over the rectangle
  `[L'/S, 2] × [−U'/S, U'/S]`, on the common mesh, is within `5 · length R / T` of
  `crossingCount J S L' U' R · fullTurn`.

Hypotheses of `marked_root_count` (all explicit arguments; none is proved here):

* `1 ≤ S`, `L + length R ≤ 2S`, `U + length R ≤ S · Rheight`, `1 ≤ F`, `1 ≤ T`;
* `offRight J R`: no entry of `R` has real part exactly `2` (the fixed right side);
* `capped J S (U + length R) R H Q`: the caps at the largest candidate half-height;
* the costs of the single-pole folds, as in `rectangle_root_count`:
  `minDegree H Q (perimeterBound Rheight) 1 T ≤ N`, `minMesh N (perimeterBound Rheight) 1 T ≤ F`,
  `36 · T ≤ F`, `30 · T ≤ 2 ^ t`.

The module does not prove `offRight` or `capped` for a given list, and it does not relate the rows
to a logarithmic derivative.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SideMarksCount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalL1 (rawDen)
open GaussianRationalNaturalScale (natScale)
open GaussianCoefficientNameBounds (unit)
open RetainedRectangleSubdivision (rectangle)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedInteriorWeightedPole (horizontalF verticalF)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedRectangleRootSelection (crossingCount)
open RetainedPoleStripGeometry (cap)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open CharacterMachinFullTurnName (fullTurnName)
open ContourCountRows (listF meshData)
open ContourCountRoots (commonMesh offSides capped rectangle_root_count)
open SideMarksLines (leftSide heightSide left_side_range height_side_range)
open SideMarksOffSides (offRight off_sides_of_mark)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The height cap of a root is monotone in the half-height. -/
theorem cap_mono (J S U V r : PTm n) (h : Γ ⊢[PRAAx] le U V) :
    Γ ⊢[PRAAx] le (cap J S U r) (cap J S V r) := by
  have scaled : Γ ⊢[PRAAx] le (U*rawDen r) (V*rawDen r) := mul_le_mul_right (rawDen r) h
  have lower : Γ ⊢[PRAAx] le (two*(U*rawDen r)+S*imagNegative r) (two*(V*rawDen r)+S*imagNegative r) :=
    add_le_add_right (S*imagNegative r) (mul_le_mul_left two scaled)
  have upper : Γ ⊢[PRAAx] le (U*rawDen r+S*imagPositive r) (V*rawDen r+S*imagPositive r) :=
    add_le_add_right (S*imagPositive r) scaled
  have both : Γ ⊢[PRAAx] le
      ((two*(U*rawDen r)+S*imagNegative r)+(U*rawDen r+S*imagPositive r))
      ((two*(V*rawDen r)+S*imagNegative r)+(V*rawDen r+S*imagPositive r)) :=
    le_trans (add_le_add_right (U*rawDen r+S*imagPositive r) lower)
      (add_le_add_left (two*(V*rawDen r)+S*imagNegative r) upper)
  exact add_le_add_left ((two*(S*rawDen r)+S*realNegative r)+S*realPositive J r) both

/-- Caps of the list at a half-height are caps at every smaller half-height. -/
theorem capped_of_le (J S U V R H Q : PTm n) (h : Γ ⊢[PRAAx] le U V)
    (caps : Γ ⊢[PRAAx] capped J S V R H Q) : Γ ⊢[PRAAx] capped J S U R H Q := by
  refine .allI (.impI ?_)
  have row := Prf.impE caps.allOpen.wk Prf.hyp0
  exact .andI (le_trans (cap_mono (Syn.shift J) (Syn.shift S) (Syn.shift U) (Syn.shift V)
    (entry (Syn.shift R) (var 0)) (Order.shift_le h).wk) row.andE₁) row.andE₂

/-- The rectangle count identity for the rectangle whose left abscissa and half-height are selected
by bounded search among `length R + 1` candidates each: no hypothesis on the position of the roots
relative to these two sides remains. -/
theorem marked_root_count (J S L U Rheight R F H Q N t z T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le (L+length R) (two*S))
    (hU : Γ ⊢[PRAAx] le (U+length R) (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (right : Γ ⊢[PRAAx] offRight J R) (caps : Γ ⊢[PRAAx] capped J S (U+length R) R H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded
      (rectangle (listF horizontalF) (listF verticalF) (commonMesh F R*leftSide J S L R) zero
        (pairT (length R) (meshData J (commonMesh F R*S) (commonMesh F R*heightSide S U R) R))
        (rowCount (commonMesh F R*S) (commonMesh F R*leftSide J S L R))
        (two*(commonMesh F R*heightSide S U R)))
      (natScale (crossingCount J S (leftSide J S L R) (heightSide S U R) R) (ap2 fullTurnName t z))
      (num 5*length R) T :=
  rectangle_root_count J S (leftSide J S L R) (heightSide S U R) Rheight R F H Q N t z T hS
    (le_trans (left_side_range J S L R).andE₂ hL) (le_trans (height_side_range S U R).andE₂ hU) hF hT
    (off_sides_of_mark J S L U R right)
    (capped_of_le J S (heightSide S U R) (U+length R) R H Q (height_side_range S U R).andE₂ caps)
    hN hM hm hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SideMarksCount
