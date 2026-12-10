import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinNodeClear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountLogRows
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularSubstitution

/-!
# The exact root product does not vanish at the nodes of the contour

`P = rootPolynomial R (length R) leading` is the coefficient list of `leading · ∏_i (X − R_i)`. The
rectangle is the one of `ContourCountRoots`, on the mesh refined by a factor `A ≥ 1`.

* `node_root_guard`: if no entry of `R` lies on a side line (`ContourCountRoots.offSides`), every
  factor `z − R_i` has positive norm numerator at a node `z` on the contour
  (`RetainedHorizontalContourClearance.rootNormGuard`), by `ContourJoinNodeClear.node_clear`.
* `value_positive`: if every factor `z − R_i` has positive norm numerator and
  `1 ≤ normNumerator leading`, then `1 ≤ normNumerator (P(z))`.
* `node_value_positive`: both together, at a node on the contour.
* `bottom_nonvanishing`, `top_nonvanishing`, `right_nonvanishing`, `left_nonvanishing`, and their
  conjunction `nonvanishing_of_off_sides`: the four formulas
  `ContourCountLogRows.nonvanishingH`, `nonvanishingV` on the sides of the rectangle (first abscissa
  index `A·L`, ordinate index `0`, `rowCount (A·S) (A·L)` cells wide, `2·A·U` cells high).
* `rectangle_log_derivative_off_sides_count`: the rectangle sum of `P'/P` is within
  `5 · length R / T` of `crossingCount J S L U R · fullTurn`; this is
  `ContourCountLogRows.rectangle_log_derivative_rows_count` without its four nonvanishing
  hypotheses.

Hypotheses of the nonvanishing theorems: `1 ≤ S`, `L ≤ 2S` (only for the right side), `1 ≤ A`,
`1 ≤ normNumerator leading` (the leading coefficient is not zero) and `offSides J S L U R`.
`offSides` is used as it stands: no strengthening is needed. Nothing else is assumed.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinNonvanishing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (product_lower norm_positive)
open GaussianRationalProductWitness (denominatorProduct denominator_positive normNumerator_congr)
open GaussianRationalReconstruction (product)
open GaussianRationalNaturalScale (natScale)
open GaussianCoefficientNameBounds (unit)
open RetainedRectangleSubdivision (rectangle)
open RetainedHorizontalContourGeometry (centered subst_centered rowCount subst_rowCount)
open RetainedHorizontalContourClearance (rootNormGuard)
open RetainedInteriorRootSquare (strictInterior)
open RetainedRectangleRootSelection (crossingBit crossingCount)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open CharacterMachinFullTurnName (fullTurnName)
open ContourCountRoots (commonMesh offSides capped)
open ContourCountLogDerivative (rootPolynomial)
open ContourCountLogRows (nonvanishingH nonvanishingV logHorizontalF logVerticalF logData
  rectangle_log_derivative_rows_count)
open ContourJoinNodeClear (onContour subst_onContour node_clear)
open scoped Fm

open private root_product_lower lower_of_raw_norm from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourClearance

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst offSides [Syn.subst_shift, Syn.shift_subst]

/-- No factor `z − R_i` vanishes at a node `z` on the contour, if no entry of `R` lies on a side
line. -/
theorem node_root_guard (J S L U R A x j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (off : Γ ⊢[PRAAx] offSides J S L U R)
    (on : Γ ⊢[PRAAx] onContour A S L U x j) :
    Γ ⊢[PRAAx] rootNormGuard R (centered J x (A*S) j (A*U)) := by
  refine .allI (.impI ?_)
  let s (y : PTm n) : PTm (n+1) := Syn.shift y
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have hS' : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have hA' : Δ ⊢[PRAAx] le one (s A) := (Order.shift_one_le hA).wk
  have avoid : Δ ⊢[PRAAx] (crossingBit (s J) (s S) (s L) (s U) (entry (s R) i) ≐ zero) ⋎
      strictInterior (s J) (s S) (s L) (s U) (entry (s R) i) := .impE off.allOpen.wk Prf.hyp0
  have on' : Δ ⊢[PRAAx] onContour (s A) (s S) (s L) (s U) (s x) (s j) := by
    simpa only [s, Syn.shift, Fm.shift, subst_onContour] using on.shift.wk
  simpa only [s, i, Δ, Syn.shift, subst_centered, PTm.subst_mul] using
    node_clear (Γ := Δ) (s J) (s S) (s L) (s U) (entry (s R) i) (s A) (s x) (s j) hS' hA' avoid on'

/-- A product of nonzero factors with a nonzero leading coefficient is nonzero. -/
theorem value_positive (R leading z : PTm n) (hl : Γ ⊢[PRAAx] le one (normNumerator leading))
    (hg : Γ ⊢[PRAAx] rootNormGuard R z) :
    Γ ⊢[PRAAx] le one (normNumerator
      (GaussianRationalHorner.evaluate (rootPolynomial R (length R) leading) z)) := by
  have hn : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower (product R (length R) z) one
      (denominatorProduct R (length R) z (length R)) := root_product_lower R z hg
  have hDl := raw_den_positive (Γ := Γ) leading
  have hDr : Γ ⊢[PRAAx] le one (denominatorProduct R (length R) z (length R)) :=
    denominator_positive _ _ _ _
  have out := product_lower leading (product R (length R) z) one (rawDen leading) one
    (denominatorProduct R (length R) z (length R)) hDl hDr (lower_of_raw_norm leading hl) hn
  have hp := norm_positive (qmul leading (product R (length R) z)) (one*one)
    (rawDen leading*denominatorProduct R (length R) z (length R))
    (positive_product _ _ (le_refl _) (le_refl _)) (positive_product _ _ hDl hDr) out
  have he : Γ ⊢[PRAAx] GaussianRationalHorner.evaluate (rootPolynomial R (length R) leading) z ≐
      qmul leading (product R (length R) z) :=
    (GaussianRationalCoefficientScaling.evaluation_linearity _ leading z).eqTrans
      (qmul_congr (.eqRefl _) (GaussianRationalReconstruction.product_evaluation R (length R) z))
  exact le_congr (.eqRefl _) (normNumerator_congr he).eqSymm hp

/-- The exact root product does not vanish at a node on the contour. -/
theorem node_value_positive (J S L U R A leading x j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (hl : Γ ⊢[PRAAx] le one (normNumerator leading))
    (off : Γ ⊢[PRAAx] offSides J S L U R) (on : Γ ⊢[PRAAx] onContour A S L U x j) :
    Γ ⊢[PRAAx] le one (normNumerator (GaussianRationalHorner.evaluate
      (rootPolynomial R (length R) leading) (centered J x (A*S) j (A*U)))) :=
  value_positive R leading _ hl (node_root_guard J S L U R A x j hS hA off on)

/-! ## The four sides -/

/-- A horizontal side all of whose nodes are on the contour. -/
theorem nonvanishing_h_of (J S L U R A leading a b m : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (hl : Γ ⊢[PRAAx] le one (normNumerator leading))
    (off : Γ ⊢[PRAAx] offSides J S L U R)
    (on : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      onContour (Syn.shift A) (Syn.shift S) (Syn.shift L) (Syn.shift U) (Syn.shift a+var 0)
        (Syn.shift b))) :
    Γ ⊢[PRAAx] nonvanishingH J (A*S) (A*U) R (length R) leading a b m := by
  refine .allI (.impI ?_)
  let s (y : PTm n) : PTm (n+1) := Syn.shift y
  let i : PTm (n+1) := var 0
  let Δ := lt i (s m) :: Γ.map Fm.shift
  have hS' : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have hA' : Δ ⊢[PRAAx] le one (s A) := (Order.shift_one_le hA).wk
  have hl' : Δ ⊢[PRAAx] le one (normNumerator (s leading)) := by
    simpa only [s, Syn.shift, GaussianRationalReciprocal.subst_normNumerator] using
      (Order.shift_one_le hl).wk
  have off' : Δ ⊢[PRAAx] offSides (s J) (s S) (s L) (s U) (s R) := by
    simpa only [s, Syn.shift, Fm.shift, subst_offSides] using off.shift.wk
  have here : Δ ⊢[PRAAx] onContour (s A) (s S) (s L) (s U) (s a+i) (s b) :=
    .impE on.allOpen.wk Prf.hyp0
  simpa only [s, i, Δ, Syn.shift, PTm.subst_mul, subst_length] using
    node_value_positive (Γ := Δ) (s J) (s S) (s L) (s U) (s R) (s A) (s leading) (s a+i) (s b)
      hS' hA' hl' off' here

/-- A vertical side all of whose nodes are on the contour. -/
theorem nonvanishing_v_of (J S L U R A leading a b m : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (hl : Γ ⊢[PRAAx] le one (normNumerator leading))
    (off : Γ ⊢[PRAAx] offSides J S L U R)
    (on : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      onContour (Syn.shift A) (Syn.shift S) (Syn.shift L) (Syn.shift U) (Syn.shift b)
        (Syn.shift a+var 0))) :
    Γ ⊢[PRAAx] nonvanishingV J (A*S) (A*U) R (length R) leading a b m := by
  refine .allI (.impI ?_)
  let s (y : PTm n) : PTm (n+1) := Syn.shift y
  let i : PTm (n+1) := var 0
  let Δ := lt i (s m) :: Γ.map Fm.shift
  have hS' : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have hA' : Δ ⊢[PRAAx] le one (s A) := (Order.shift_one_le hA).wk
  have hl' : Δ ⊢[PRAAx] le one (normNumerator (s leading)) := by
    simpa only [s, Syn.shift, GaussianRationalReciprocal.subst_normNumerator] using
      (Order.shift_one_le hl).wk
  have off' : Δ ⊢[PRAAx] offSides (s J) (s S) (s L) (s U) (s R) := by
    simpa only [s, Syn.shift, Fm.shift, subst_offSides] using off.shift.wk
  have here : Δ ⊢[PRAAx] onContour (s A) (s S) (s L) (s U) (s b) (s a+i) :=
    .impE on.allOpen.wk Prf.hyp0
  simpa only [s, i, Δ, Syn.shift, PTm.subst_mul, subst_length] using
    node_value_positive (Γ := Δ) (s J) (s S) (s L) (s U) (s R) (s A) (s leading) (s b) (s a+i)
      hS' hA' hl' off' here

/-- An index below `p ∸ q` added to `q` stays below `p`. -/
theorem lt_of_lt_monus {i p q : PTm n} (h : Γ ⊢[PRAAx] lt i (monus p q)) : Γ ⊢[PRAAx] lt (q+i) p := by
  refine .orE (le_total q p) ?_ ?_
  · exact le_congr (add_succ q i) (eq_add_of_le Prf.hyp0).eqSymm (add_le_add_left q h.wk)
  · have z : le p q :: Γ ⊢[PRAAx] monus p q ≐ zero := Prf.hyp0
    exact not_succ_le_self i _ (le_trans (le_congr (.eqRefl _) z h.wk) (zero_le i))

theorem bottom_on (A S L U i : PTm n) (hi : Γ ⊢[PRAAx] lt i (rowCount (A*S) (A*L))) :
    Γ ⊢[PRAAx] onContour A S L U (A*L+i) zero :=
  .andI (.andI (le_add_right (A*L) i) (.andI (le_of_lt (lt_of_lt_monus hi)) (zero_le _)))
    (.orI₂ (.orI₁ (.eqRefl zero)))

theorem top_on (A S L U i : PTm n) (hi : Γ ⊢[PRAAx] lt i (rowCount (A*S) (A*L))) :
    Γ ⊢[PRAAx] onContour A S L U (A*L+i) (zero+two*(A*U)) :=
  .andI (.andI (le_add_right (A*L) i) (.andI (le_of_lt (lt_of_lt_monus hi))
    (le_congr (zero_add (two*(A*U))).eqSymm (.eqRefl _) (le_refl (two*(A*U))))))
    (.orI₂ (.orI₂ (zero_add (two*(A*U)))))

theorem right_on (A S L U i : PTm n) (hLA : Γ ⊢[PRAAx] le (A*L) (two*(A*S)))
    (hi : Γ ⊢[PRAAx] lt i (two*(A*U))) :
    Γ ⊢[PRAAx] onContour A S L U (A*L+rowCount (A*S) (A*L)) (zero+i) :=
  .andI (.andI (le_add_right (A*L) _) (.andI
    (le_congr (eq_add_of_le hLA) (.eqRefl _) (le_refl (two*(A*S))))
    (le_congr (zero_add i).eqSymm (.eqRefl _) (le_of_lt hi))))
    (.orI₁ (.orI₂ (eq_add_of_le hLA).eqSymm))

theorem left_on (A S L U i : PTm n) (hLA : Γ ⊢[PRAAx] le (A*L) (two*(A*S)))
    (hi : Γ ⊢[PRAAx] lt i (two*(A*U))) :
    Γ ⊢[PRAAx] onContour A S L U (A*L) (zero+i) :=
  .andI (.andI (le_refl (A*L)) (.andI hLA (le_congr (zero_add i).eqSymm (.eqRefl _) (le_of_lt hi))))
    (.orI₁ (.orI₁ (.eqRefl (A*L))))

/-- The left abscissa is not to the right of the right side. -/
theorem left_le_right (A S L : PTm n) (hL : Γ ⊢[PRAAx] le L (two*S)) :
    Γ ⊢[PRAAx] le (A*L) (two*(A*S)) :=
  le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left A hL)

theorem bottom_nonvanishing (J S L U R A leading : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (hl : Γ ⊢[PRAAx] le one (normNumerator leading))
    (off : Γ ⊢[PRAAx] offSides J S L U R) :
    Γ ⊢[PRAAx] nonvanishingH J (A*S) (A*U) R (length R) leading (A*L) zero (rowCount (A*S) (A*L)) := by
  refine nonvanishing_h_of J S L U R A leading (A*L) zero (rowCount (A*S) (A*L)) hS hA hl off
    (.allI (.impI ?_))
  let s (y : PTm n) : PTm (n+1) := Syn.shift y
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (rowCount (A*S) (A*L))) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (rowCount (s A*s S) (s A*s L)) := by
    simpa only [Δ, s, Syn.shift, subst_rowCount, PTm.subst_mul] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s (rowCount (A*S) (A*L))))
  simpa only [s, i, Δ, Syn.shift, PTm.subst_mul, ConciseIPRA.PTm.subst_zero] using
    bottom_on (Γ := Δ) (s A) (s S) (s L) (s U) i live

theorem top_nonvanishing (J S L U R A leading : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (hl : Γ ⊢[PRAAx] le one (normNumerator leading))
    (off : Γ ⊢[PRAAx] offSides J S L U R) :
    Γ ⊢[PRAAx] nonvanishingH J (A*S) (A*U) R (length R) leading (A*L) (zero+two*(A*U))
      (rowCount (A*S) (A*L)) := by
  refine nonvanishing_h_of J S L U R A leading (A*L) (zero+two*(A*U)) (rowCount (A*S) (A*L)) hS hA hl
    off (.allI (.impI ?_))
  let s (y : PTm n) : PTm (n+1) := Syn.shift y
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (rowCount (A*S) (A*L))) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (rowCount (s A*s S) (s A*s L)) := by
    simpa only [Δ, s, Syn.shift, subst_rowCount, PTm.subst_mul] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s (rowCount (A*S) (A*L))))
  simpa only [s, i, Δ, Syn.shift, PTm.subst_mul, PTm.subst_add, two, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using top_on (Γ := Δ) (s A) (s S) (s L) (s U) i live

theorem right_nonvanishing (J S L U R A leading : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hA : Γ ⊢[PRAAx] le one A)
    (hl : Γ ⊢[PRAAx] le one (normNumerator leading)) (off : Γ ⊢[PRAAx] offSides J S L U R) :
    Γ ⊢[PRAAx] nonvanishingV J (A*S) (A*U) R (length R) leading zero (A*L+rowCount (A*S) (A*L))
      (two*(A*U)) := by
  refine nonvanishing_v_of J S L U R A leading zero (A*L+rowCount (A*S) (A*L)) (two*(A*U)) hS hA hl
    off (.allI (.impI ?_))
  let s (y : PTm n) : PTm (n+1) := Syn.shift y
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (two*(A*U))) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (two*(s A*s U)) := by
    simpa only [Δ, s, Syn.shift, PTm.subst_mul, two, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s (two*(A*U))))
  have hLA : Δ ⊢[PRAAx] le (s A*s L) (two*(s A*s S)) := by
    simpa only [s, Syn.shift, PTm.subst_mul, two, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using (Order.shift_le (left_le_right A S L hL)).wk
  simpa only [s, i, Δ, Syn.shift, PTm.subst_mul, PTm.subst_add, subst_rowCount,
    ConciseIPRA.PTm.subst_zero] using right_on (Γ := Δ) (s A) (s S) (s L) (s U) i hLA live

theorem left_nonvanishing (J S L U R A leading : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hA : Γ ⊢[PRAAx] le one A)
    (hl : Γ ⊢[PRAAx] le one (normNumerator leading)) (off : Γ ⊢[PRAAx] offSides J S L U R) :
    Γ ⊢[PRAAx] nonvanishingV J (A*S) (A*U) R (length R) leading zero (A*L) (two*(A*U)) := by
  refine nonvanishing_v_of J S L U R A leading zero (A*L) (two*(A*U)) hS hA hl off (.allI (.impI ?_))
  let s (y : PTm n) : PTm (n+1) := Syn.shift y
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (two*(A*U))) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (two*(s A*s U)) := by
    simpa only [Δ, s, Syn.shift, PTm.subst_mul, two, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s (two*(A*U))))
  have hLA : Δ ⊢[PRAAx] le (s A*s L) (two*(s A*s S)) := by
    simpa only [s, Syn.shift, PTm.subst_mul, two, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using (Order.shift_le (left_le_right A S L hL)).wk
  simpa only [s, i, Δ, Syn.shift, PTm.subst_mul, ConciseIPRA.PTm.subst_zero] using
    left_on (Γ := Δ) (s A) (s S) (s L) (s U) i hLA live

/-- **The exact root product does not vanish at the nodes of the contour**, if no root lies on a
side line and the leading coefficient is not zero. -/
theorem nonvanishing_of_off_sides (J S L U R A leading : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hA : Γ ⊢[PRAAx] le one A)
    (hl : Γ ⊢[PRAAx] le one (normNumerator leading)) (off : Γ ⊢[PRAAx] offSides J S L U R) :
    Γ ⊢[PRAAx]
      (nonvanishingH J (A*S) (A*U) R (length R) leading (A*L) zero (rowCount (A*S) (A*L)) ⋏
        nonvanishingH J (A*S) (A*U) R (length R) leading (A*L) (zero+two*(A*U))
          (rowCount (A*S) (A*L))) ⋏
      (nonvanishingV J (A*S) (A*U) R (length R) leading zero (A*L+rowCount (A*S) (A*L))
          (two*(A*U)) ⋏
        nonvanishingV J (A*S) (A*U) R (length R) leading zero (A*L) (two*(A*U))) :=
  .andI (.andI (bottom_nonvanishing J S L U R A leading hS hA hl off)
    (top_nonvanishing J S L U R A leading hS hA hl off))
    (.andI (right_nonvanishing J S L U R A leading hS hL hA hl off)
      (left_nonvanishing J S L U R A leading hS hL hA hl off))

/-- The rectangle sum of `P'/P` for the exact root product `P = leading · ∏_i (X − R_i)` is within
`5 · length R / T` of the number of roots inside the rectangle times the full turn, if no root lies
on a side line and the leading coefficient is not zero. -/
theorem rectangle_log_derivative_off_sides_count (J S L U Rheight R F H Q N t z T leading : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (off : Γ ⊢[PRAAx] offSides J S L U R) (caps : Γ ⊢[PRAAx] capped J S U R H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t))
    (hl : Γ ⊢[PRAAx] le one (normNumerator leading)) :
    Γ ⊢[PRAAx] distanceBounded
      (rectangle logHorizontalF logVerticalF (commonMesh F R*L) zero
        (logData J (commonMesh F R*S) (commonMesh F R*U) (rootPolynomial R (length R) leading))
        (rowCount (commonMesh F R*S) (commonMesh F R*L)) (two*(commonMesh F R*U)))
      (natScale (crossingCount J S L U R) (ap2 fullTurnName t z)) (num 5*length R) T := by
  have hA : Γ ⊢[PRAAx] le one (commonMesh F R) :=
    positive_product _ _ hF (RetainedInteriorCommonMesh.common_denominator_positive R)
  exact rectangle_log_derivative_rows_count J S L U Rheight R F H Q N t z T leading hS hL hU hF hT
    off caps hN hM hm hp
    (bottom_nonvanishing J S L U R (commonMesh F R) leading hS hA hl off)
    (top_nonvanishing J S L U R (commonMesh F R) leading hS hA hl off)
    (right_nonvanishing J S L U R (commonMesh F R) leading hS hL hA hl off)
    (left_nonvanishing J S L U R (commonMesh F R) leading hS hL hA hl off)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinNonvanishing
