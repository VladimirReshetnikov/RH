import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksNodes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SideMarksOffSides

/-!
# The tube marks avoid the side lines exactly

The sides selected by `TubeMarksSearch` are at distance at least `e/S` from every root of the list.
For `e ≥ 1` this contains the exact statement of `SideMarksLines`: no root lies on a side line, so
the tube marks can replace the exact marks wherever `ContourCountRoots.offSides` is consumed (the
count identity, the nonvanishing of the root product at the nodes).

* `apart_ne`: `|a − b| ≥ c` and `1 ≤ c` give `a ≠ b`.
* `entry_off_sides_of_tube`: a point outside the tubes of the left line and of the two horizontal
  lines, which is not on the right side, has crossing bit zero or is strictly interior.
* `off_right_of_tube`: `offRightTube J S e R` with `e ≥ 1` gives `SideMarksOffSides.offRight J R`.
* `off_sides_of_tube_mark`:
  `offSides J S (tubeLeftSide J S L e R) (tubeHeightSide S U e R) R` from `1 ≤ e` and
  `offRight J R`.

Hypotheses: `1 ≤ e`, and `offRight J R` (no entry of `R` has real part exactly `2`) for the last
statement; it is not proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksOffSides

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalL1 (rawDen raw_den_positive)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative
  strict_of_bit)
open RetainedRectangleRootSelection (crossingBit crossing_bit_cases)
open ContourCountRoots (offSides)
open SideMarksOffSides (offRight)
open TubeMarksSearch (apart leftTube rightTube bottomTube topTube tubeLeftSide tubeHeightSide
  subst_tubeLeftSide subst_tubeHeightSide left_tube height_tube)
open TubeMarksNodes (offRightTube)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Numbers at distance at least `c ≥ 1` are different. -/
theorem apart_ne {a b c : PTm n} (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] apart a b c) :
    Γ ⊢[PRAAx] neg (a ≐ b) := by
  refine .impI (.orE h.wk ?_ ?_)
  · have far : (le (a+c) b) :: (a ≐ b) :: Γ ⊢[PRAAx] le (a+c) b := Prf.hyp0
    have same : (le (a+c) b) :: (a ≐ b) :: Γ ⊢[PRAAx] a ≐ b := Prf.hyp1
    have pos : (le (a+c) b) :: (a ≐ b) :: Γ ⊢[PRAAx] le one c := hc.wk2
    have bad : (le (a+c) b) :: (a ≐ b) :: Γ ⊢[PRAAx] le one zero := by
      ipra_le (sl far + sl pos) with (natEq same)
    exact lt_irrefl zero _ bad
  · have far : (le (b+c) a) :: (a ≐ b) :: Γ ⊢[PRAAx] le (b+c) a := Prf.hyp0
    have same : (le (b+c) a) :: (a ≐ b) :: Γ ⊢[PRAAx] a ≐ b := Prf.hyp1
    have pos : (le (b+c) a) :: (a ≐ b) :: Γ ⊢[PRAAx] le one c := hc.wk2
    have bad : (le (b+c) a) :: (a ≐ b) :: Γ ⊢[PRAAx] le one zero := by
      ipra_le (sl far + sl pos) with (natEq same)
    exact lt_irrefl zero _ bad

/-- A point outside the tubes of the left line and of the horizontal lines, and not on the right
side, is outside the closed rectangle or strictly inside it. -/
theorem entry_off_sides_of_tube (J S L U e r : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (left : Γ ⊢[PRAAx] leftTube J S L e r)
    (heights : Γ ⊢[PRAAx] bottomTube S U e r ⋏ topTube S U e r)
    (right : Γ ⊢[PRAAx] (crossingBit J S L U r ≐ one) ⟶
      neg (realPositive J r ≐ two*rawDen r+realNegative r)) :
    Γ ⊢[PRAAx] (crossingBit J S L U r ≐ zero) ⋎ strictInterior J S L U r := by
  have hc : Γ ⊢[PRAAx] le one (e*rawDen r) := Common.one_le_mul _ _ he (raw_den_positive r)
  exact .orE (crossing_bit_cases J S L U r) (.orI₁ Prf.hyp0)
    (.orI₂ (strict_of_bit J S L U r Prf.hyp0 (apart_ne hc left).wk (right.wk.impE Prf.hyp0)
      (apart_ne hc heights.andE₁).wk (apart_ne hc heights.andE₂).wk))

/-- A point whose real part is at distance at least `e/S ≥ 1/S` from `2` does not have real part
`2`. -/
theorem right_ne_of_tube (J S e r : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (tube : Γ ⊢[PRAAx] rightTube J S e r) :
    Γ ⊢[PRAAx] neg (realPositive J r ≐ two*rawDen r+realNegative r) := by
  have hc : Γ ⊢[PRAAx] le one (e*rawDen r) := Common.one_le_mul _ _ he (raw_den_positive r)
  exact .impI ((apart_ne hc tube).wk.impE
    ((congrMul (.eqRefl S) Prf.hyp0).eqTrans (by ipra_ring)).eqSymm)

/-- No entry of a list outside the tube of the line `Re = 2` has real part exactly `2`. -/
theorem off_right_of_tube (J S e R : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (tube : Γ ⊢[PRAAx] offRightTube J S e R) : Γ ⊢[PRAAx] offRight J R :=
  .allI (.impI (right_ne_of_tube _ _ _ _ (Order.shift_one_le he).wk
    (tube.allOpen.wk.impE Prf.hyp0)))

/-- **No entry of the list lies on a side of the rectangle with the tube marks**, if no entry has
real part exactly `2`. -/
theorem off_sides_of_tube_mark (J S L U e R : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (right : Γ ⊢[PRAAx] offRight J R) :
    Γ ⊢[PRAAx] offSides J S (tubeLeftSide J S L e R) (tubeHeightSide S U e R) R := by
  unfold offSides
  rw [show Syn.shift (tubeLeftSide J S L e R) =
      tubeLeftSide (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift e) (Syn.shift R) from
        subst_tubeLeftSide _ J S L e R,
    show Syn.shift (tubeHeightSide S U e R) =
      tubeHeightSide (Syn.shift S) (Syn.shift U) (Syn.shift e) (Syn.shift R) from
        subst_tubeHeightSide _ S U e R]
  exact .allI (.impI (entry_off_sides_of_tube _ _ _ _ _ _ (Order.shift_one_le he).wk
    (left_tube _ _ _ _ _ (var 0) Prf.hyp0) (height_tube _ _ _ _ (var 0) Prf.hyp0)
    (.impI (right.allOpen.wk.impE Prf.hyp0).wk)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksOffSides
