import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountRoots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronTurnNormalization

/-!
# The pole contradiction in contour form

Two rows are sampled on the same rectangle: a model row `(f, g)` with datum `u`, and a window row
`(f', g')` with datum `u'`.

* `lower_bounded_absurd`: `|q| ≥ A/B` and `|q| ≤ C/D` with `C · B < A · D` derive every formula.
* `contour_contradiction` (abstract form). Suppose
  - the rectangle sum of the model is within `e₁/T` of `target`,
  - `|target| ≥ c/Tc` (`GaussianRationalLowerBounds.lower`),
  - the rectangle sum of the window has norm at most `e₂/T`,
  - the two rows agree within `ε/D` at every node of the four sides
    (`ContourCountAgreement.nodesAgree`), and `ε · 2(w + h)/D ≤ δ/T` (the perimeter payment:
    `2(w + h)` nodes, the mesh weight being part of the samples),
  - `(e₁ + δ + e₂)/T < c/Tc`.
  Then every formula is derivable.
* `natural_point_lower`, `count_turn_lower`: `|N · fullTurn| ≥ 6 · N` for the sample of the full turn
  at every precision (from `RetainedPerronTurnNormalization.full_turn_lower_six`).
* `rectangle_row_count`: a row that agrees with the row of `Σ_i 1/(z − R_i)` at the nodes has its
  rectangle sum within `(δ + 5 · length R)/T` of `crossingCount · fullTurn`.
* `root_count_contradiction` (concrete form): the model is the row of `Σ_i 1/(z − R_i)` of
  `ContourCountRoots.rectangle_root_count`; its hypotheses, the window bound, the agreement at the
  nodes and `5 · length R + δ + e₂ < 6 · crossingCount · T` derive every formula.

Everything in the signatures is a hypothesis: the module does not prove the window bound, the
agreement of a window with a model at the nodes, or that a root lies inside the contour
(`crossingCount ≥ 1` is needed for the last inequality to hold).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountContradiction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (scale oneCode normSq normSq_scale normSq_one)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded bounded_to_cleared)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_congr lower_to_cleared lower_from_representation product_lower)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_triangle_same
  norm_from_distance_same)
open GaussianRationalNaturalScale (natScale naturalPoint natural_point_represents natScale_as_product)
open GaussianCoefficientNameBounds (unit)
open RetainedRectangleSubdivision (rectangle)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedInteriorWeightedPole (horizontalF verticalF)
open RetainedRectangleRootSelection (crossingCount)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open CharacterMachinFullTurnName (fullTurnName)
open RetainedPerronTurnNormalization (full_turn_lower_six)
open ContourCountRows (listF meshData)
open ContourCountRoots (commonMesh offSides capped rectangle_root_count)
open ContourCountAgreement (nodesAgree rectangle_agreement)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A lower bound `A/B` and an upper bound `C/D` on the norm of the same Gaussian rational with
`C/D < A/B` are contradictory. -/
theorem lower_bounded_absurd (q A B C D : PTm n) (φ : Fm PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (lo : Γ ⊢[PRAAx] lower q A B) (up : Γ ⊢[PRAAx] bounded q C D)
    (gap : Γ ⊢[PRAAx] lt (C*B) (A*D)) : Γ ⊢[PRAAx] φ := by
  have hE := raw_den_positive (Γ := Γ) q
  have l := lower_to_cleared q (rawGaussian q) (rawDen q) A B hE hB (raw_represents q) lo
  have u := bounded_to_cleared q (rawGaussian q) (rawDen q) C D hE hD (raw_represents q) up
  have both : Γ ⊢[PRAAx] le ((A*D)*(A*D)*(rawDen q*rawDen q)) ((C*B)*(C*B)*(rawDen q*rawDen q)) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (D*D) l))
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right (B*B) u))
  have hAD : Γ ⊢[PRAAx] le one (A*D) := le_trans (Common.one_le_succ (C*B)) gap
  have sq : Γ ⊢[PRAAx] lt ((C*B)*(C*B)) ((A*D)*(A*D)) :=
    lt_of_le_of_lt (mul_le_mul_left (C*B) (le_of_lt gap)) (Order.mul_lt_mul_right hAD gap)
  exact le_lt_absurd φ both (Order.mul_lt_mul_right (positive_product _ _ hE hE) sq)

/-- The pole contradiction in contour form: a model row whose rectangle sum is near a value far
from zero and a window row whose rectangle sum is small cannot agree at the nodes. -/
theorem contour_contradiction (f g f' g' : PR 3) (x y u u' w h target c Tc e₁ e₂ ε D δ T : PTm n)
    (φ : Fm PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hTc : Γ ⊢[PRAAx] le one Tc) (hD : Γ ⊢[PRAAx] le one D)
    (model : Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u w h) target e₁ T)
    (far : Γ ⊢[PRAAx] lower target c Tc)
    (window : Γ ⊢[PRAAx] bounded (rectangle f' g' x y u' w h) e₂ T)
    (bottom : Γ ⊢[PRAAx] nodesAgree f f' x y u u' w ε D)
    (top : Γ ⊢[PRAAx] nodesAgree f f' x (y+h) u u' w ε D)
    (right : Γ ⊢[PRAAx] nodesAgree g g' y (x+w) u u' h ε D)
    (left : Γ ⊢[PRAAx] nodesAgree g g' y x u u' h ε D)
    (perimeter : Γ ⊢[PRAAx] le ((ε*(two*(w+h)))*T) (δ*D))
    (budget : Γ ⊢[PRAAx] lt ((e₁+δ+e₂)*Tc) (c*T)) : Γ ⊢[PRAAx] φ := by
  have agree := distance_radius_mono _ _ _ _ _ _ hD hT perimeter
    (rectangle_agreement f g f' g' x y u u' w h ε D hD bottom top right left)
  have d₁ := distance_symmetric _ _ _ _ hT model
  have d₂ := distance_triangle_same _ _ _ _ _ _ hT d₁ agree
  have b := norm_from_distance_same hT d₂ window
  exact lower_bounded_absurd target c Tc (e₁+δ+e₂) T φ hTc hT far b budget

/-- The Gaussian natural number `N` has norm at least `N`. -/
theorem natural_point_lower (N : PTm n) : Γ ⊢[PRAAx] lower (naturalPoint N) N one := by
  have norm : Γ ⊢[PRAAx] normSq (scale N oneCode) ≐ N*N :=
    (normSq_scale N oneCode).eqTrans ((congrMul (.eqRefl _) normSq_one).eqTrans (by ipra_ring))
  exact lower_from_representation _ _ _ _ _ (le_refl one) (le_refl one) (natural_point_represents N)
    (le_congr (by ipra_ring) (norm.eqSymm.eqTrans (by ipra_ring)) (le_refl (N*N)))

/-- `N` full turns have norm at least `6 · N`, at every precision of the sample. -/
theorem count_turn_lower (N t z : PTm n) :
    Γ ⊢[PRAAx] lower (natScale N (ap2 fullTurnName t z)) (N*num 6) (one*one) :=
  lower_congr (natScale_as_product N (ap2 fullTurnName t z)).eqSymm (.eqRefl _) (.eqRefl _)
    (product_lower (naturalPoint N) (ap2 fullTurnName t z) N one (num 6) one (le_refl one) (le_refl one)
      (natural_point_lower N) (full_turn_lower_six t z))

/-- The left abscissa index, the width and the height of the rectangle on the common mesh, and the
datum of the row of the list of roots. -/
abbrev meshLeft (F R L : PTm n) : PTm n := commonMesh F R*L
abbrev meshWidth (F R S L : PTm n) : PTm n := rowCount (commonMesh F R*S) (commonMesh F R*L)
abbrev meshHeight (F R U : PTm n) : PTm n := two*(commonMesh F R*U)
abbrev rootDatum (J S U R F : PTm n) : PTm n :=
  pairT (length R) (meshData J (commonMesh F R*S) (commonMesh F R*U) R)

/-- A row that agrees with the row of `Σ_i 1/(z − R_i)` at the nodes of the contour has its
rectangle sum within `(δ + 5 · length R)/T` of the count of the roots inside times the full turn. -/
theorem rectangle_row_count (J S L U Rheight R F H Q N t z T : PTm n) (f' g' : PR 3)
    (u' ε D δ : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (off : Γ ⊢[PRAAx] offSides J S L U R) (caps : Γ ⊢[PRAAx] capped J S U R H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t))
    (hD : Γ ⊢[PRAAx] le one D)
    (bottom : Γ ⊢[PRAAx] nodesAgree (listF horizontalF) f' (meshLeft F R L) zero (rootDatum J S U R F) u'
      (meshWidth F R S L) ε D)
    (top : Γ ⊢[PRAAx] nodesAgree (listF horizontalF) f' (meshLeft F R L) (zero+meshHeight F R U)
      (rootDatum J S U R F) u' (meshWidth F R S L) ε D)
    (right : Γ ⊢[PRAAx] nodesAgree (listF verticalF) g' zero (meshLeft F R L+meshWidth F R S L)
      (rootDatum J S U R F) u' (meshHeight F R U) ε D)
    (left : Γ ⊢[PRAAx] nodesAgree (listF verticalF) g' zero (meshLeft F R L) (rootDatum J S U R F) u'
      (meshHeight F R U) ε D)
    (perimeter : Γ ⊢[PRAAx] le ((ε*(two*(meshWidth F R S L+meshHeight F R U)))*T) (δ*D)) :
    Γ ⊢[PRAAx] distanceBounded
      (rectangle f' g' (meshLeft F R L) zero u' (meshWidth F R S L) (meshHeight F R U))
      (natScale (crossingCount J S L U R) (ap2 fullTurnName t z)) (δ+num 5*length R) T := by
  have model := rectangle_root_count J S L U Rheight R F H Q N t z T hS hL hU hF hT off caps hN hM hm hp
  have agree := distance_radius_mono _ _ _ _ _ _ hD hT perimeter
    (rectangle_agreement (listF horizontalF) (listF verticalF) f' g' (meshLeft F R L) zero
      (rootDatum J S U R F) u' (meshWidth F R S L) (meshHeight F R U) ε D hD bottom top right left)
  exact distance_triangle_same _ _ _ _ _ _ hT (distance_symmetric _ _ _ _ hT agree) model

/-- The pole contradiction for a list of roots: the row of `Σ_i 1/(z − R_i)` winds
`crossingCount` times, a window row with a small rectangle sum agrees with it at the nodes, and
the errors are below `6 · crossingCount`. -/
theorem root_count_contradiction (J S L U Rheight R F H Q N t z T : PTm n) (f' g' : PR 3)
    (u' e₂ ε D δ : PTm n) (φ : Fm PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (off : Γ ⊢[PRAAx] offSides J S L U R) (caps : Γ ⊢[PRAAx] capped J S U R H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t))
    (hD : Γ ⊢[PRAAx] le one D)
    (window : Γ ⊢[PRAAx] bounded
      (rectangle f' g' (meshLeft F R L) zero u' (meshWidth F R S L) (meshHeight F R U)) e₂ T)
    (bottom : Γ ⊢[PRAAx] nodesAgree (listF horizontalF) f' (meshLeft F R L) zero (rootDatum J S U R F) u'
      (meshWidth F R S L) ε D)
    (top : Γ ⊢[PRAAx] nodesAgree (listF horizontalF) f' (meshLeft F R L) (zero+meshHeight F R U)
      (rootDatum J S U R F) u' (meshWidth F R S L) ε D)
    (right : Γ ⊢[PRAAx] nodesAgree (listF verticalF) g' zero (meshLeft F R L+meshWidth F R S L)
      (rootDatum J S U R F) u' (meshHeight F R U) ε D)
    (left : Γ ⊢[PRAAx] nodesAgree (listF verticalF) g' zero (meshLeft F R L) (rootDatum J S U R F) u'
      (meshHeight F R U) ε D)
    (perimeter : Γ ⊢[PRAAx] le ((ε*(two*(meshWidth F R S L+meshHeight F R U)))*T) (δ*D))
    (budget : Γ ⊢[PRAAx] lt (num 5*length R+δ+e₂) (num 6*crossingCount J S L U R*T)) :
    Γ ⊢[PRAAx] φ := by
  have model := rectangle_root_count J S L U Rheight R F H Q N t z T hS hL hU hF hT off caps hN hM hm hp
  exact contour_contradiction (listF horizontalF) (listF verticalF) f' g' (meshLeft F R L) zero
    (rootDatum J S U R F) u' (meshWidth F R S L) (meshHeight F R U)
    (natScale (crossingCount J S L U R) (ap2 fullTurnName t z)) (crossingCount J S L U R*num 6) (one*one)
    (num 5*length R) e₂ ε D δ T φ hT (positive_product one one (le_refl one) (le_refl one)) hD model
    (count_turn_lower (crossingCount J S L U R) t z) window bottom top right left perimeter
    (lt_congr (by ipra_ring) (by ipra_ring) budget)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountContradiction
