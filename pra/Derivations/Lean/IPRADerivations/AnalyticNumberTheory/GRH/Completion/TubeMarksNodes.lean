import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinNodeClear

/-!
# A node on a side is at distance `e/S` from every root outside the tube of the side line

The rectangle has the real part between `L/S` and `2` and the imaginary part between `−U/S` and
`U/S` in the chart anchored at `J`; on the mesh refined by a factor `A ≥ 1` its nodes are
`centered J x (A·S) j (A·U)` (real part `x/(A·S)`, imaginary part `(j − A·U)/(A·S)`), as in
`ContourJoinNodeClear`. The tubes are those of `TubeMarksSearch`: `leftTube J S L e r`,
`rightTube J S e r`, `bottomTube S U e r`, `topTube S U e r` say that the real (imaginary) part of
the Gaussian rational `r` is at distance at least `e/S` from the side line.

The distance from a point of a line to `r` is at least the distance from the line to `r`:

* `real_distance`, `height_distance`: if the cleared real parts (imaginary parts) of a node and of
  `r` differ by at least `c` and `e·(S·rawDen r) ≤ F·c`, then `|node − r| ≥ e/F`
  (`GaussianRationalLowerBounds.lower`), from the existing clearances
  `RetainedVerticalContourClearance.factor_real_lower`,
  `RetainedHorizontalContourClearance.factor_lower`.
* `line_node_distance`: a node with abscissa `x = A·l` and a point `r` whose real part is at
  distance `≥ e/S` from `l/S`: `|node − r| ≥ e/S`. `left_node_distance` (`l = L`) and
  `right_node_distance` (`x = 2·A·S`) are its two instances.
* `bottom_node_distance` (`j = 0`), `top_node_distance` (`j = 2·A·U`): the same on the horizontal
  sides.
* `node_distance`: for `r` outside all four tubes (`tubeAway J S L U e r`) and a node on the contour
  (`ContourJoinNodeClear.onContour A S L U x j`), `|node − r| ≥ e/S`.

For a list `R` (`factorsApart R z e F`: `|z − R_i| ≥ e/F` for every `i < length R`):

* `offLeftTube J S L e R`, `offRightTube J S e R`, `offHeightTube S U e R`: every entry of `R` is
  outside the tube of the left line, of the line `Re = 2`, of both horizontal lines.
* `left_side_apart`, `right_side_apart`, `bottom_side_apart`, `top_side_apart`: `factorsApart` at a
  node of the side from the corresponding list statement.
* `off_left_tube_of_mark`, `off_height_tube_of_mark`: the sides selected by
  `TubeMarksSearch.tubeLeftSide`, `tubeHeightSide` satisfy `offLeftTube`, `offHeightTube`, with no
  hypothesis.

Hypotheses: `1 ≤ S`, `1 ≤ A`, the equation that places the node on the side, and the tube statement
of that side. Not proved here: `offRightTube` for any list (the right side `Re = 2` is fixed; the
marks do not control it).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksNodes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ComplexLogarithmRemainder (re im)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (qsub)
open GaussianRationalL1 (rawGaussian rawDen)
open GaussianRationalLowerBounds (lower)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RetainedHorizontalContourClearance (factor_lower)
open RetainedVerticalContourClearance (factor_real_lower)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open QuarticTaylorCoefficientProgram (anchor)
open ContourJoinNodeClear (onContour)
open TubeMarksSearch (apart leftTube rightTube bottomTube topTube subst_leftTube subst_rightTube
  subst_bottomTube subst_topTube tubeLeftSide tubeHeightSide subst_tubeLeftSide
  subst_tubeHeightSide left_tube height_tube)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev v (t : PTm n) : Groth (Q Γ) := Groth.ι (Q.mk Γ t)

/-! ## The absolute difference of two separated numbers -/

theorem le_ad_left {a b c : PTm n} (h : Γ ⊢[PRAAx] le (a+c) b) : Γ ⊢[PRAAx] le c (ad a b) := by
  have m : Γ ⊢[PRAAx] monus b a ≐ c+monus b (a+c) :=
    Common.monus_of_eq ((eq_add_of_le h).eqTrans (by ipra_ring))
  exact le_of_eq_add (d := monus a b+monus b (a+c))
    ((congrAdd (.eqRefl (monus a b)) m).eqTrans (by ipra_ring))

theorem le_ad_right {a b c : PTm n} (h : Γ ⊢[PRAAx] le (b+c) a) : Γ ⊢[PRAAx] le c (ad a b) := by
  have m : Γ ⊢[PRAAx] monus a b ≐ c+monus a (b+c) :=
    Common.monus_of_eq ((eq_add_of_le h).eqTrans (by ipra_ring))
  exact le_of_eq_add (d := monus a (b+c)+monus b a)
    ((congrAdd m (.eqRefl (monus b a))).eqTrans (by ipra_ring))

/-! ## Distance in one coordinate -/

/-- Cleared real parts that differ by at least `c`: the node is at distance at least `e/F` from
`r`, if `e/F ≤ c/(S·rawDen r)`. -/
theorem real_distance (J x S a b r e F c : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] apart (rawDen r*x+S*realNegative r) (S*realPositive J r) c)
    (hc : Γ ⊢[PRAAx] le (e*(S*rawDen r)) (F*c)) :
    Γ ⊢[PRAAx] lower (qsub (centered J x S a b) r) e F := by
  have gap : Γ ⊢[PRAAx] le c (ad (rawDen r*x+S*(re (rawGaussian r)).neg)
      (rawDen r*(S*anchor J)+S*(re (rawGaussian r)).pos)) := by
    refine .orE far ?_ ?_
    · exact le_ad_left (le_congr (.eqRefl _) (by unfold realPositive; ipra_ring) Prf.hyp0)
    · exact le_ad_right (le_congr (congrAdd (by unfold realPositive; ipra_ring) (.eqRefl c))
        (.eqRefl _) Prf.hyp0)
  exact factor_real_lower J x S a b r e F hS hF (le_trans hc (mul_le_mul_left F gap))

/-- Cleared imaginary parts that differ by at least `c`: the node is at distance at least `e/F`
from `r`, if `e/F ≤ c/(S·rawDen r)`. -/
theorem height_distance (J x S tpos tneg r e F c : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] apart (rawDen r*tpos+S*imagNegative r) (rawDen r*tneg+S*imagPositive r) c)
    (hc : Γ ⊢[PRAAx] le (e*(S*rawDen r)) (F*c)) :
    Γ ⊢[PRAAx] lower (qsub (centered J x S tpos tneg) r) e F := by
  have gap : Γ ⊢[PRAAx] le c (ad (rawDen r*tpos+S*(im (rawGaussian r)).neg)
      (rawDen r*tneg+S*(im (rawGaussian r)).pos)) := by
    refine .orE far ?_ ?_
    · exact le_ad_left Prf.hyp0
    · exact le_ad_right Prf.hyp0
  exact factor_lower J x S tpos tneg r e F hS hF (le_trans hc (mul_le_mul_left F gap))

/-! ## The cleared comparisons on the refined mesh -/

private theorem line_le (A S l D P Q E x : PTm n) (ex : Γ ⊢[PRAAx] x ≐ A*l)
    (h : Γ ⊢[PRAAx] le (l*D+S*P+E) (S*Q)) : Γ ⊢[PRAAx] le (D*x+(A*S)*P+A*E) ((A*S)*Q) := by
  ipra_le (v A * sl h) with (v D * natEq ex)

private theorem line_ge (A S l D P Q E x : PTm n) (ex : Γ ⊢[PRAAx] x ≐ A*l)
    (h : Γ ⊢[PRAAx] le (S*Q+E) (l*D+S*P)) : Γ ⊢[PRAAx] le ((A*S)*Q+A*E) (D*x+(A*S)*P) := by
  ipra_le (v A * sl h) with (v D * natEq ex)

private theorem bottom_le (A S U D P Q E j : PTm n) (ej : Γ ⊢[PRAAx] j ≐ zero)
    (h : Γ ⊢[PRAAx] le (S*P+E) (U*D+S*Q)) :
    Γ ⊢[PRAAx] le (D*j+(A*S)*P+A*E) (D*(A*U)+(A*S)*Q) := by
  ipra_le (v A * sl h) with (v D * natEq ej)

private theorem bottom_ge (A S U D P Q E j : PTm n) (ej : Γ ⊢[PRAAx] j ≐ zero)
    (h : Γ ⊢[PRAAx] le (U*D+S*Q+E) (S*P)) :
    Γ ⊢[PRAAx] le (D*(A*U)+(A*S)*Q+A*E) (D*j+(A*S)*P) := by
  ipra_le (v A * sl h) with (v D * natEq ej)

private theorem top_le (A S U D P Q E j : PTm n) (ej : Γ ⊢[PRAAx] j ≐ two*(A*U))
    (h : Γ ⊢[PRAAx] le (U*D+S*P+E) (S*Q)) :
    Γ ⊢[PRAAx] le (D*j+(A*S)*P+A*E) (D*(A*U)+(A*S)*Q) := by
  ipra_le (v A * sl h) with (v D * natEq ej)

private theorem top_ge (A S U D P Q E j : PTm n) (ej : Γ ⊢[PRAAx] j ≐ two*(A*U))
    (h : Γ ⊢[PRAAx] le (S*Q+E) (U*D+S*P)) :
    Γ ⊢[PRAAx] le (D*(A*U)+(A*S)*Q+A*E) (D*j+(A*S)*P) := by
  ipra_le (v A * sl h) with (v D * natEq ej)

private theorem pay (e A S D : PTm n) : Γ ⊢[PRAAx] le (e*((A*S)*D)) (S*(A*(e*D))) := by
  ipra_le 0

/-! ## The four sides -/

/-- A node with abscissa `x = A·l` and a point whose real part is at distance at least `e/S` from
`l/S`. -/
theorem line_node_distance (J S l r A x tp tn e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (ex : Γ ⊢[PRAAx] x ≐ A*l)
    (tube : Γ ⊢[PRAAx] apart (l*rawDen r+S*realNegative r) (S*realPositive J r) (e*rawDen r)) :
    Γ ⊢[PRAAx] lower (qsub (centered J x (A*S) tp tn) r) e S := by
  have far : Γ ⊢[PRAAx] apart (rawDen r*x+(A*S)*realNegative r) ((A*S)*realPositive J r)
      (A*(e*rawDen r)) := by
    refine .orE tube ?_ ?_
    · exact .orI₁ (line_le A S l (rawDen r) (realNegative r) (realPositive J r) (e*rawDen r) x
        ex.wk Prf.hyp0)
    · exact .orI₂ (line_ge A S l (rawDen r) (realNegative r) (realPositive J r) (e*rawDen r) x
        ex.wk Prf.hyp0)
  exact real_distance J x (A*S) tp tn r e S (A*(e*rawDen r)) (positive_product _ _ hA hS) hS far
    (pay e A S (rawDen r))

/-- A node on the left side. -/
theorem left_node_distance (J S L r A x tp tn e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (ex : Γ ⊢[PRAAx] x ≐ A*L)
    (tube : Γ ⊢[PRAAx] leftTube J S L e r) :
    Γ ⊢[PRAAx] lower (qsub (centered J x (A*S) tp tn) r) e S :=
  line_node_distance J S L r A x tp tn e hS hA ex tube

/-- A node on the right side `Re = 2`. -/
theorem right_node_distance (J S r A x tp tn e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (ex : Γ ⊢[PRAAx] x ≐ two*(A*S))
    (tube : Γ ⊢[PRAAx] rightTube J S e r) :
    Γ ⊢[PRAAx] lower (qsub (centered J x (A*S) tp tn) r) e S :=
  line_node_distance J S (S+S) r A x tp tn e hS hA (ex.eqTrans (by ipra_ring)) tube

/-- A node on the bottom side. -/
theorem bottom_node_distance (J S U r A x j e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (ej : Γ ⊢[PRAAx] j ≐ zero)
    (tube : Γ ⊢[PRAAx] bottomTube S U e r) :
    Γ ⊢[PRAAx] lower (qsub (centered J x (A*S) j (A*U)) r) e S := by
  have far : Γ ⊢[PRAAx] apart (rawDen r*j+(A*S)*imagNegative r)
      (rawDen r*(A*U)+(A*S)*imagPositive r) (A*(e*rawDen r)) := by
    refine .orE tube ?_ ?_
    · exact .orI₁ (bottom_le A S U (rawDen r) (imagNegative r) (imagPositive r) (e*rawDen r) j
        ej.wk Prf.hyp0)
    · exact .orI₂ (bottom_ge A S U (rawDen r) (imagNegative r) (imagPositive r) (e*rawDen r) j
        ej.wk Prf.hyp0)
  exact height_distance J x (A*S) j (A*U) r e S (A*(e*rawDen r)) (positive_product _ _ hA hS) hS
    far (pay e A S (rawDen r))

/-- A node on the top side. -/
theorem top_node_distance (J S U r A x j e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (ej : Γ ⊢[PRAAx] j ≐ two*(A*U))
    (tube : Γ ⊢[PRAAx] topTube S U e r) :
    Γ ⊢[PRAAx] lower (qsub (centered J x (A*S) j (A*U)) r) e S := by
  have far : Γ ⊢[PRAAx] apart (rawDen r*j+(A*S)*imagNegative r)
      (rawDen r*(A*U)+(A*S)*imagPositive r) (A*(e*rawDen r)) := by
    refine .orE tube ?_ ?_
    · exact .orI₂ (top_ge A S U (rawDen r) (imagNegative r) (imagPositive r) (e*rawDen r) j
        ej.wk Prf.hyp0)
    · exact .orI₁ (top_le A S U (rawDen r) (imagNegative r) (imagPositive r) (e*rawDen r) j
        ej.wk Prf.hyp0)
  exact height_distance J x (A*S) j (A*U) r e S (A*(e*rawDen r)) (positive_product _ _ hA hS) hS
    far (pay e A S (rawDen r))

/-- The point `r` is at distance at least `e/S` from each of the four side lines. -/
def tubeAway (J S L U e r : PTm n) : Fm PTm n :=
  leftTube J S L e r ⋏ (rightTube J S e r ⋏ (bottomTube S U e r ⋏ topTube S U e r))

ipra_subst tubeAway

/-- **A node of the contour is at distance at least `e/S` from a point outside the four tubes.** -/
theorem node_distance (J S L U r A x j e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (tube : Γ ⊢[PRAAx] tubeAway J S L U e r)
    (on : Γ ⊢[PRAAx] onContour A S L U x j) :
    Γ ⊢[PRAAx] lower (qsub (centered J x (A*S) j (A*U)) r) e S := by
  refine .orE on.andE₂ ?_ ?_
  · refine .orE Prf.hyp0 ?_ ?_
    · exact left_node_distance J S L r A x j (A*U) e hS.wk2 hA.wk2 Prf.hyp0 tube.andE₁.wk2
    · exact right_node_distance J S r A x j (A*U) e hS.wk2 hA.wk2 Prf.hyp0 tube.andE₂.andE₁.wk2
  · refine .orE Prf.hyp0 ?_ ?_
    · exact bottom_node_distance J S U r A x j e hS.wk2 hA.wk2 Prf.hyp0
        tube.andE₂.andE₂.andE₁.wk2
    · exact top_node_distance J S U r A x j e hS.wk2 hA.wk2 Prf.hyp0 tube.andE₂.andE₂.andE₂.wk2

/-! ## Lists -/

/-- `|z − R_i| ≥ e/F` for every entry of the list `R`. -/
def factorsApart (R z e F : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    lower (qsub (Syn.shift z) (entry (Syn.shift R) (var 0))) (Syn.shift e) (Syn.shift F))

/-- Every entry of `R` has real part at distance at least `e/S` from `L/S`. -/
def offLeftTube (J S L e R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    leftTube (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift e) (entry (Syn.shift R) (var 0)))

/-- Every entry of `R` has real part at distance at least `e/S` from `2`. -/
def offRightTube (J S e R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    rightTube (Syn.shift J) (Syn.shift S) (Syn.shift e) (entry (Syn.shift R) (var 0)))

/-- Every entry of `R` has imaginary part at distance at least `e/S` from `−U/S` and from `U/S`. -/
def offHeightTube (S U e R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    (bottomTube (Syn.shift S) (Syn.shift U) (Syn.shift e) (entry (Syn.shift R) (var 0)) ⋏
      topTube (Syn.shift S) (Syn.shift U) (Syn.shift e) (entry (Syn.shift R) (var 0))))

ipra_subst factorsApart [Syn.subst_shift, Syn.shift_subst]
ipra_subst offLeftTube [Syn.subst_shift, Syn.shift_subst]
ipra_subst offRightTube [Syn.subst_shift, Syn.shift_subst]
ipra_subst offHeightTube [Syn.subst_shift, Syn.shift_subst]

/-- One entry of a list of separated factors. -/
theorem factor_at (R z e F i : PTm n) (h : Γ ⊢[PRAAx] factorsApart R z e F)
    (hi : Γ ⊢[PRAAx] lt i (length R)) : Γ ⊢[PRAAx] lower (qsub z (entry R i)) e F := by
  have rule : Γ ⊢[PRAAx] lt i (length R) ⟶ lower (qsub z (entry R i)) e F := by
    simpa only [factorsApart, Fm.subst_imp, subst_lt, subst_length,
      GaussianRationalLowerBounds.subst_lower, GaussianRationalMetric.subst_qsub, subst_entry,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact Prf.impE rule hi

/-- The nodes of the left side are at distance at least `e/S` from every entry of the list. -/
theorem left_side_apart (J S L R A x tp tn e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (ex : Γ ⊢[PRAAx] x ≐ A*L)
    (off : Γ ⊢[PRAAx] offLeftTube J S L e R) :
    Γ ⊢[PRAAx] factorsApart R (centered J x (A*S) tp tn) e S := by
  unfold factorsApart
  ipra_enter [hi] with [hS, hA, ex] using [subst_centered, PTm.subst_mul]
  exact left_node_distance _ _ _ _ _ _ _ _ _ hS hA ex (Prf.impE off.allOpen.wk hi)

/-- The nodes of the right side are at distance at least `e/S` from every entry of the list. -/
theorem right_side_apart (J S R A x tp tn e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (ex : Γ ⊢[PRAAx] x ≐ two*(A*S))
    (off : Γ ⊢[PRAAx] offRightTube J S e R) :
    Γ ⊢[PRAAx] factorsApart R (centered J x (A*S) tp tn) e S := by
  unfold factorsApart
  ipra_enter [hi] with [hS, hA, ex] using [subst_centered, PTm.subst_mul, two, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact right_node_distance _ _ _ _ _ _ _ _ hS hA ex (Prf.impE off.allOpen.wk hi)

/-- The nodes of the bottom side are at distance at least `e/S` from every entry of the list. -/
theorem bottom_side_apart (J S U R A x j e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (ej : Γ ⊢[PRAAx] j ≐ zero)
    (off : Γ ⊢[PRAAx] offHeightTube S U e R) :
    Γ ⊢[PRAAx] factorsApart R (centered J x (A*S) j (A*U)) e S := by
  unfold factorsApart
  ipra_enter [hi] with [hS, hA, ej] using [subst_centered, PTm.subst_mul,
    ConciseIPRA.PTm.subst_zero]
  exact bottom_node_distance _ _ _ _ _ _ _ _ hS hA ej (Prf.impE off.allOpen.wk hi).andE₁

/-- The nodes of the top side are at distance at least `e/S` from every entry of the list. -/
theorem top_side_apart (J S U R A x j e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (ej : Γ ⊢[PRAAx] j ≐ two*(A*U))
    (off : Γ ⊢[PRAAx] offHeightTube S U e R) :
    Γ ⊢[PRAAx] factorsApart R (centered J x (A*S) j (A*U)) e S := by
  unfold factorsApart
  ipra_enter [hi] with [hS, hA, ej] using [subst_centered, PTm.subst_mul, two, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact top_node_distance _ _ _ _ _ _ _ _ hS hA ej (Prf.impE off.allOpen.wk hi).andE₂

/-- The selected left side is at distance at least `e/S` from the real part of every entry. -/
theorem off_left_tube_of_mark (J S L e R : PTm n) :
    Γ ⊢[PRAAx] offLeftTube J S (tubeLeftSide J S L e R) e R := by
  unfold offLeftTube
  rw [show Syn.shift (tubeLeftSide J S L e R) =
      tubeLeftSide (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift e) (Syn.shift R) from
        subst_tubeLeftSide _ J S L e R]
  exact .allI (.impI (left_tube _ _ _ _ _ (var 0) Prf.hyp0))

/-- Plus and minus the selected half-height are at distance at least `e/S` from the imaginary part
of every entry. -/
theorem off_height_tube_of_mark (S U e R : PTm n) :
    Γ ⊢[PRAAx] offHeightTube S (tubeHeightSide S U e R) e R := by
  unfold offHeightTube
  rw [show Syn.shift (tubeHeightSide S U e R) =
      tubeHeightSide (Syn.shift S) (Syn.shift U) (Syn.shift e) (Syn.shift R) from
        subst_tubeHeightSide _ S U e R]
  exact .allI (.impI (height_tube _ _ _ _ (var 0) Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksNodes
