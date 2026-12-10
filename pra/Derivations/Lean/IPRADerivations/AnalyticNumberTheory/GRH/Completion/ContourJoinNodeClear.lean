import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountRoots
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalContourClearance

/-!
# A node of the contour is not a root that is off the sides

The rectangle has the real part between `L/S` and `2` and the imaginary part between `−U/S` and
`U/S` in the chart anchored at `J`. On the mesh refined by a factor `A ≥ 1` its nodes are
`centered J x (A·S) j (A·U)` with `A·L ≤ x ≤ 2·A·S` and `0 ≤ j ≤ 2·A·U`; a node lies on the contour
when `x = A·L`, `x = 2·A·S`, `j = 0` or `j = 2·A·U` (`onContour A S L U x j`).

A Gaussian rational `r` is *off the sides* when its crossing bit is zero (it is outside the closed
rectangle) or it is strictly inside (`RetainedInteriorRootSquare.strictInterior`); this is the
disjunction quantified in `ContourCountRoots.offSides`.

* `gap_positive`: `a ≠ b` gives `1 ≤ |a − b|` for the absolute difference of natural numbers.
* `real_clear`, `height_clear`: if the cleared real parts (cleared imaginary parts) of a node and of
  `r` differ, the norm numerator of `node − r` is positive (from the existing clearances
  `RetainedVerticalContourClearance.factor_real_lower` and
  `RetainedHorizontalContourClearance.factor_lower`).
* `exterior_cases`: a point with crossing bit zero violates one of the four cleared tests strictly.
* `node_clear`: for `r` off the sides and a node on the contour,
  `1 ≤ normNumerator (centered J x (A·S) j (A·U) − r)`. An exterior `r` is separated from every
  point of the closed rectangle in one coordinate; a strictly interior `r` is separated from each
  side line in the coordinate fixed on that side.

Hypotheses: `1 ≤ S`, `1 ≤ A`, the disjunction for `r`, and `onContour`. No strengthening of
`offSides` is needed: a point on a side line segment has crossing bit one and is not strictly
interior.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinNodeClear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (re im)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive)
open GaussianRationalLowerBounds (norm_positive)
open RetainedHorizontalContourGeometry (centered)
open RetainedHorizontalContourClearance (rootGapNumerator rootGapDenominator factor_lower)
open RetainedVerticalContourClearance (realGapNumerator factor_real_lower)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedRectangleRootSelection (crossingBit crossing_bit_iff)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Natural-number order -/

theorem ne_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] neg (a ≐ b) :=
  .impI (lt_irrefl b _ (lt_congr Prf.hyp0 (.eqRefl b) h.wk))

theorem ne_of_gt {a b : PTm n} (h : Γ ⊢[PRAAx] lt b a) : Γ ⊢[PRAAx] neg (a ≐ b) :=
  .impI (lt_irrefl b _ (lt_congr (.eqRefl b) Prf.hyp0 h.wk))

theorem lt_add_left (c : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] lt (c+a) (c+b) :=
  le_congr (add_succ c a) (.eqRefl _) (add_le_add_left c h)

/-- Different natural numbers have a positive absolute difference. -/
theorem gap_positive {a b : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ b)) : Γ ⊢[PRAAx] le one (ad a b) := by
  refine .orE (zero_or_succ (ad a b)) ?_ ?_
  · exact .botE _ (.impE h.wk
      (le_antisymm (Common.add_eq_zero_left Prf.hyp0) (Common.add_eq_zero_right Prf.hyp0)))
  · exact le_of_eq_add (d := pred (ad a b)) (Prf.hyp0.eqTrans (by ipra_ring))

/-! ## The eight cleared comparisons -/

/-- A point to the left of the rectangle and a node with `A·L ≤ x`. -/
theorem left_gap (A S L D X xN x : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] lt (S*X) (L*D+S*xN)) (hx : Γ ⊢[PRAAx] le (A*L) x) :
    Γ ⊢[PRAAx] lt ((A*S)*X) (D*x+(A*S)*xN) :=
  lt_of_lt_of_le
    (lt_congr (by ipra_ring : Γ ⊢[PRAAx] A*(S*X) ≐ (A*S)*X)
      (by ipra_ring : Γ ⊢[PRAAx] A*(L*D+S*xN) ≐ D*(A*L)+(A*S)*xN) (Order.mul_lt_mul_left hA h))
    (add_le_add_right ((A*S)*xN) (mul_le_mul_left D hx))

/-- A point to the right of the rectangle and a node with `x ≤ 2·A·S`. -/
theorem right_gap (A S D X xN x : PTm n) (hAS : Γ ⊢[PRAAx] le one (A*S))
    (h : Γ ⊢[PRAAx] lt (two*D+xN) X) (hx : Γ ⊢[PRAAx] le x (two*(A*S))) :
    Γ ⊢[PRAAx] lt (D*x+(A*S)*xN) ((A*S)*X) :=
  lt_of_le_of_lt
    (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] D*(two*(A*S))+(A*S)*xN ≐ (A*S)*(two*D+xN))
      (add_le_add_right ((A*S)*xN) (mul_le_mul_left D hx)))
    (Order.mul_lt_mul_left hAS h)

/-- A point below the rectangle and any node. -/
theorem below_gap (A S U D y yN j : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] lt (U*D+S*y) (S*yN)) :
    Γ ⊢[PRAAx] lt (D*(A*U)+(A*S)*y) (D*j+(A*S)*yN) :=
  lt_of_lt_of_le
    (lt_congr (by ipra_ring : Γ ⊢[PRAAx] A*(U*D+S*y) ≐ D*(A*U)+(A*S)*y)
      (by ipra_ring : Γ ⊢[PRAAx] A*(S*yN) ≐ (A*S)*yN) (Order.mul_lt_mul_left hA h))
    (le_add_left ((A*S)*yN) (D*j))

/-- A point above the rectangle and a node with `j ≤ 2·A·U`. -/
theorem above_gap (A S U D y yN j : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] lt (U*D+S*yN) (S*y)) (hj : Γ ⊢[PRAAx] le j (two*(A*U))) :
    Γ ⊢[PRAAx] lt (D*j+(A*S)*yN) (D*(A*U)+(A*S)*y) :=
  lt_of_le_of_lt
    (le_congr (.eqRefl _)
      (by ipra_ring : Γ ⊢[PRAAx] D*(two*(A*U))+(A*S)*yN ≐ D*(A*U)+A*(U*D+S*yN))
      (add_le_add_right ((A*S)*yN) (mul_le_mul_left D hj)))
    (lt_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] D*(A*U)+A*(S*y) ≐ D*(A*U)+(A*S)*y)
      (lt_add_left (D*(A*U)) (Order.mul_lt_mul_left hA h)))

/-- A strictly interior point and a node on the left side. -/
theorem strict_left (A S L D X xN x : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] lt (L*D+S*xN) (S*X)) (e : Γ ⊢[PRAAx] x ≐ A*L) :
    Γ ⊢[PRAAx] lt (D*x+(A*S)*xN) ((A*S)*X) :=
  lt_congr
    ((by ipra_ring : Γ ⊢[PRAAx] A*(L*D+S*xN) ≐ D*(A*L)+(A*S)*xN).eqTrans
      (congrAdd (congrMul (.eqRefl D) e.eqSymm) (.eqRefl _)))
    (by ipra_ring : Γ ⊢[PRAAx] A*(S*X) ≐ (A*S)*X) (Order.mul_lt_mul_left hA h)

/-- A strictly interior point and a node on the right side. -/
theorem strict_right (A S D X xN x : PTm n) (hAS : Γ ⊢[PRAAx] le one (A*S))
    (h : Γ ⊢[PRAAx] lt X (two*D+xN)) (e : Γ ⊢[PRAAx] x ≐ two*(A*S)) :
    Γ ⊢[PRAAx] lt ((A*S)*X) (D*x+(A*S)*xN) :=
  lt_congr (.eqRefl _)
    ((by ipra_ring : Γ ⊢[PRAAx] (A*S)*(two*D+xN) ≐ D*(two*(A*S))+(A*S)*xN).eqTrans
      (congrAdd (congrMul (.eqRefl D) e.eqSymm) (.eqRefl _)))
    (Order.mul_lt_mul_left hAS h)

/-- A strictly interior point and a node on the bottom side. -/
theorem strict_bottom (A S U D y yN j : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] lt (S*yN) (U*D+S*y)) (e : Γ ⊢[PRAAx] j ≐ zero) :
    Γ ⊢[PRAAx] lt (D*j+(A*S)*yN) (D*(A*U)+(A*S)*y) :=
  lt_congr
    ((by ipra_ring : Γ ⊢[PRAAx] A*(S*yN) ≐ D*zero+(A*S)*yN).eqTrans
      (congrAdd (congrMul (.eqRefl D) e.eqSymm) (.eqRefl _)))
    (by ipra_ring : Γ ⊢[PRAAx] A*(U*D+S*y) ≐ D*(A*U)+(A*S)*y) (Order.mul_lt_mul_left hA h)

/-- A strictly interior point and a node on the top side. -/
theorem strict_top (A S U D y yN j : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] lt (S*y) (U*D+S*yN)) (e : Γ ⊢[PRAAx] j ≐ two*(A*U)) :
    Γ ⊢[PRAAx] lt (D*(A*U)+(A*S)*y) (D*j+(A*S)*yN) :=
  lt_congr (by ipra_ring : Γ ⊢[PRAAx] D*(A*U)+A*(S*y) ≐ D*(A*U)+(A*S)*y)
    ((by ipra_ring : Γ ⊢[PRAAx] D*(A*U)+A*(U*D+S*yN) ≐ D*(two*(A*U))+(A*S)*yN).eqTrans
      (congrAdd (congrMul (.eqRefl D) e.eqSymm) (.eqRefl _)))
    (lt_add_left (D*(A*U)) (Order.mul_lt_mul_left hA h))

/-! ## Clearance in one coordinate -/

/-- Different cleared real parts: the node is not the point `r`. -/
theorem real_clear (J x S a b r : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hne : Γ ⊢[PRAAx] neg (rawDen r*x+S*realNegative r ≐ S*realPositive J r)) :
    Γ ⊢[PRAAx] le one (normNumerator (qsub (centered J x S a b) r)) := by
  have hE : Γ ⊢[PRAAx] le one (rootGapDenominator S r) :=
    positive_product _ _ hS (raw_den_positive r)
  have value : Γ ⊢[PRAAx] rawDen r*(S*anchor J)+S*(re (rawGaussian r)).pos ≐ S*realPositive J r := by
    unfold realPositive
    ipra_ring
  have hne' : Γ ⊢[PRAAx] neg (rawDen r*x+S*(re (rawGaussian r)).neg ≐
      rawDen r*(S*anchor J)+S*(re (rawGaussian r)).pos) :=
    .impI (.impE hne.wk (Prf.hyp0.eqTrans value.wk))
  have gap : Γ ⊢[PRAAx] le one (realGapNumerator J x S r) := gap_positive hne'
  have hg : Γ ⊢[PRAAx] le (one*rootGapDenominator S r)
      (rootGapDenominator S r*realGapNumerator J x S r) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (rootGapDenominator S r) gap)
  exact norm_positive _ one (rootGapDenominator S r) (le_refl one) hE
    (factor_real_lower J x S a b r one (rootGapDenominator S r) hS hE hg)

/-- Different cleared imaginary parts: the node is not the point `r`. -/
theorem height_clear (J x S tpos tneg r : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hne : Γ ⊢[PRAAx] neg (rawDen r*tpos+S*imagNegative r ≐ rawDen r*tneg+S*imagPositive r)) :
    Γ ⊢[PRAAx] le one (normNumerator (qsub (centered J x S tpos tneg) r)) := by
  have hE : Γ ⊢[PRAAx] le one (rootGapDenominator S r) :=
    positive_product _ _ hS (raw_den_positive r)
  have gap : Γ ⊢[PRAAx] le one (rootGapNumerator S tpos tneg r) := gap_positive hne
  have hg : Γ ⊢[PRAAx] le (one*rootGapDenominator S r)
      (rootGapDenominator S r*rootGapNumerator S tpos tneg r) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (rootGapDenominator S r) gap)
  exact norm_positive _ one (rootGapDenominator S r) (le_refl one) hE
    (factor_lower J x S tpos tneg r one (rootGapDenominator S r) hS hE hg)

/-! ## Points off the sides -/

/-- A point with crossing bit zero violates one of the four cleared tests of the closed rectangle
strictly. -/
theorem exterior_cases (J S L U r : PTm n) (miss : Γ ⊢[PRAAx] crossingBit J S L U r ≐ zero) :
    Γ ⊢[PRAAx] (lt (S*realPositive J r) (L*rawDen r+S*realNegative r) ⋎
        lt (two*rawDen r+realNegative r) (realPositive J r)) ⋎
      (lt (U*rawDen r+S*imagPositive r) (S*imagNegative r) ⋎
        lt (U*rawDen r+S*imagNegative r) (S*imagPositive r)) := by
  refine .orE (lt_or_le (S*realPositive J r) (L*rawDen r+S*realNegative r)) (.orI₁ (.orI₁ Prf.hyp0)) ?_
  refine .orE (lt_or_le (two*rawDen r+realNegative r) (realPositive J r)) (.orI₁ (.orI₂ Prf.hyp0)) ?_
  refine .orE (lt_or_le (U*rawDen r+S*imagPositive r) (S*imagNegative r)) (.orI₂ (.orI₁ Prf.hyp0)) ?_
  refine .orE (lt_or_le (U*rawDen r+S*imagNegative r) (S*imagPositive r)) (.orI₂ (.orI₂ Prf.hyp0)) ?_
  let Δ := le (S*imagPositive r) (U*rawDen r+S*imagNegative r) ::
    le (S*imagNegative r) (U*rawDen r+S*imagPositive r) ::
    le (realPositive J r) (two*rawDen r+realNegative r) ::
    le (L*rawDen r+S*realNegative r) (S*realPositive J r) :: Γ
  have t₀ : Δ ⊢[PRAAx] le (L*rawDen r+S*realNegative r) (S*realPositive J r) := Prf.hyp0.wk.wk.wk
  have t₁ : Δ ⊢[PRAAx] le (realPositive J r) (two*rawDen r+realNegative r) := Prf.hyp0.wk.wk
  have t₂ : Δ ⊢[PRAAx] le (S*imagNegative r) (U*rawDen r+S*imagPositive r) := Prf.hyp0.wk
  have t₃ : Δ ⊢[PRAAx] le (S*imagPositive r) (U*rawDen r+S*imagNegative r) := Prf.hyp0
  have hit : Δ ⊢[PRAAx] crossingBit J S L U r ≐ one :=
    .impE (crossing_bit_iff J S L U r).andE₂ (.andI t₀ (.andI t₁ (.andI t₂ t₃)))
  exact .botE _ (Foundations.BoundedReflection.one_ne_zero _ (hit.eqSymm.eqTrans miss.wk.wk.wk.wk))

/-- The node `(x, j)` of the mesh refined by `A` lies on the contour of the rectangle. -/
def onContour (A S L U x j : PTm n) : Fm PTm n :=
  (le (A*L) x ⋏ (le x (two*(A*S)) ⋏ le j (two*(A*U)))) ⋏
    (((x ≐ A*L) ⋎ (x ≐ two*(A*S))) ⋎ ((j ≐ zero) ⋎ (j ≐ two*(A*U))))

ipra_subst onContour [two]

/-- **A node of the contour is not a point off the sides.** -/
theorem node_clear (J S L U r A x j : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (avoid : Γ ⊢[PRAAx] (crossingBit J S L U r ≐ zero) ⋎ strictInterior J S L U r)
    (on : Γ ⊢[PRAAx] onContour A S L U x j) :
    Γ ⊢[PRAAx] le one (normNumerator (qsub (centered J x (A*S) j (A*U)) r)) := by
  have hAS : Γ ⊢[PRAAx] le one (A*S) := positive_product _ _ hA hS
  have hx₀ := on.andE₁.andE₁
  have hx₁ := on.andE₁.andE₂.andE₁
  have hj := on.andE₁.andE₂.andE₂
  refine .orE avoid ?_ ?_
  · have miss : (crossingBit J S L U r ≐ zero) :: Γ ⊢[PRAAx] crossingBit J S L U r ≐ zero := Prf.hyp0
    refine .orE (exterior_cases J S L U r miss) ?_ ?_
    · refine .orE Prf.hyp0 ?_ ?_
      · exact real_clear J x (A*S) j (A*U) r hAS.wk.wk.wk
          (ne_of_gt (left_gap A S L (rawDen r) (realPositive J r) (realNegative r) x hA.wk.wk.wk
            Prf.hyp0 hx₀.wk.wk.wk))
      · exact real_clear J x (A*S) j (A*U) r hAS.wk.wk.wk
          (ne_of_lt (right_gap A S (rawDen r) (realPositive J r) (realNegative r) x hAS.wk.wk.wk
            Prf.hyp0 hx₁.wk.wk.wk))
    · refine .orE Prf.hyp0 ?_ ?_
      · exact height_clear J x (A*S) j (A*U) r hAS.wk.wk.wk
          (ne_of_gt (below_gap A S U (rawDen r) (imagPositive r) (imagNegative r) j hA.wk.wk.wk
            Prf.hyp0))
      · exact height_clear J x (A*S) j (A*U) r hAS.wk.wk.wk
          (ne_of_lt (above_gap A S U (rawDen r) (imagPositive r) (imagNegative r) j hA.wk.wk.wk
            Prf.hyp0 hj.wk.wk.wk))
  · have hi : strictInterior J S L U r :: Γ ⊢[PRAAx] strictInterior J S L U r := Prf.hyp0
    refine .orE on.andE₂.wk ?_ ?_
    · refine .orE Prf.hyp0 ?_ ?_
      · exact real_clear J x (A*S) j (A*U) r hAS.wk.wk.wk
          (ne_of_lt (strict_left A S L (rawDen r) (realPositive J r) (realNegative r) x hA.wk.wk.wk
            hi.andE₁.wk.wk Prf.hyp0))
      · exact real_clear J x (A*S) j (A*U) r hAS.wk.wk.wk
          (ne_of_gt (strict_right A S (rawDen r) (realPositive J r) (realNegative r) x hAS.wk.wk.wk
            hi.andE₂.andE₁.wk.wk Prf.hyp0))
    · refine .orE Prf.hyp0 ?_ ?_
      · exact height_clear J x (A*S) j (A*U) r hAS.wk.wk.wk
          (ne_of_lt (strict_bottom A S U (rawDen r) (imagPositive r) (imagNegative r) j hA.wk.wk.wk
            hi.andE₂.andE₂.andE₁.wk.wk Prf.hyp0))
      · exact height_clear J x (A*S) j (A*U) r hAS.wk.wk.wk
          (ne_of_gt (strict_top A S U (rawDen r) (imagPositive r) (imagNegative r) j hA.wk.wk.wk
            hi.andE₂.andE₂.andE₂.wk.wk Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinNodeClear
