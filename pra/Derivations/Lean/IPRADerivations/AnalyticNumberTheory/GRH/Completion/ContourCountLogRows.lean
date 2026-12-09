import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountLogDerivative

/-!
# Concrete rows of a logarithmic derivative on the rectangle mesh

`logHorizontalF` and `logVerticalF` are sampled rows (programs with three arguments, as
`RetainedRectangleSubdivision.rectangle` takes them) with the datum `logData J S U C`: at the mesh
node `z = centered J x S j U` they return the mesh weight of the side times
`logDerivative C z = P'(z)/P(z)`, where `C` is a coefficient list
(`log_horizontal_at`, `log_vertical_at`). The weights are those of the pole rows
`RetainedInteriorWeightedPole.horizontalF`, `verticalF` at residue `1`.

* `log_row_h`, `log_row_v`: for `C = rootPolynomial R N leading` these rows satisfy
  `ContourCountLogDerivative.logRowH`, `logRowV` on a side, if the norm numerator of `P` is positive
  at every node of the side (`nonvanishingH`, `nonvanishingV`).
* `rectangle_log_derivative_rows_count`: the rectangle sum of `P'/P`, for the exact root product
  `P` of the list `R`, is within `5 · length R / T` of `crossingCount J S L U R · fullTurn`.

Hypotheses of `rectangle_log_derivative_rows_count`: those of
`ContourCountRoots.rectangle_root_count`, and the four formulas `nonvanishingH`/`nonvanishingV`
(the norm numerator of `P(z)` is at least one at every node of the contour). The module does not
derive the nonvanishing at the nodes from the position of the roots.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountLogRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (reciprocal qone subst_qone normNumerator)
open GaussianRationalNaturalScale (natScale)
open GaussianCoefficientNameBounds (unit)
open RetainedRectangleSubdivision (rectangle)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RetainedRightContourRootSum (contourStep subst_contourStep)
open RetainedInteriorWeightedPole (horizontalStep subst_horizontalStep)
open RetainedRectangleRootSelection (crossingCount)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open CharacterMachinFullTurnName (fullTurnName)
open ContourCountRoots (commonMesh offSides capped)
open ContourCountContradiction (meshLeft meshWidth meshHeight)
open ContourCountLogDerivative (rootPolynomial logDerivative logRowH logRowV rectangle_log_derivative_count)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The datum of the rows of a logarithmic derivative: the mesh and the coefficient list. -/
def logData (J S U C : PTm n) : PTm n := pairT (pairT J S) (pairT U C)

/-- The horizontal sample: abscissa index `x`, ordinate index `j`. -/
def logHValue (x j u : PTm n) : PTm n :=
  qmul (qmul (horizontalStep (sndT (fstT u))) qone)
    (logDerivative (sndT (sndT u)) (centered (fstT (fstT u)) x (sndT (fstT u)) j (fstT (sndT u))))

/-- The vertical sample: ordinate index `j` first, abscissa index `x` second. -/
def logVValue (j x u : PTm n) : PTm n :=
  qmul (qmul (contourStep (sndT (fstT u))) qone)
    (logDerivative (sndT (sndT u)) (centered (fstT (fstT u)) x (sndT (fstT u)) j (fstT (sndT u))))

ipra_subst logData
ipra_subst logDerivative
ipra_subst logHValue
ipra_subst logVValue

def logHorizontalF : PR 3 := PTm.toPR (logHValue (var 0) (var 1) (var 2))
def logVerticalF : PR 3 := PTm.toPR (logVValue (var 0) (var 1) (var 2))

theorem log_horizontal_at (x j J S U C : PTm n) :
    Γ ⊢[PRAAx] ap3 logHorizontalF x j (logData J S U C) ≐
      qmul (qmul (horizontalStep S) qone) (logDerivative C (centered J x S j U)) := by
  have run : Γ ⊢[PRAAx] ap3 logHorizontalF x j (logData J S U C) ≐ logHValue x j (logData J S U C) := by
    simpa only [logHorizontalF, ap3, subst_logHValue, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (logHValue (var 0) (var 1) (var 2) : PTm 3) ![x, j, logData J S U C]
  have a := fst_pair (Γ := Γ) (pairT J S) (pairT U C)
  have b := snd_pair (Γ := Γ) (pairT J S) (pairT U C)
  refine run.eqTrans ?_
  unfold logHValue
  ipra_congr (qmul (qmul (horizontalStep (var 0)) qone)
      (logDerivative (var 1) (centered (var 2) (var 3) (var 0) (var 4) (var 5))) : PTm 6)
    with [a.sndE, b.sndE, a.fstE, .eqRefl x, .eqRefl j, b.fstE] using [logData]

theorem log_vertical_at (x j J S U C : PTm n) :
    Γ ⊢[PRAAx] ap3 logVerticalF j x (logData J S U C) ≐
      qmul (qmul (contourStep S) qone) (logDerivative C (centered J x S j U)) := by
  have run : Γ ⊢[PRAAx] ap3 logVerticalF j x (logData J S U C) ≐ logVValue j x (logData J S U C) := by
    simpa only [logVerticalF, ap3, subst_logVValue, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (logVValue (var 0) (var 1) (var 2) : PTm 3) ![j, x, logData J S U C]
  have a := fst_pair (Γ := Γ) (pairT J S) (pairT U C)
  have b := snd_pair (Γ := Γ) (pairT J S) (pairT U C)
  refine run.eqTrans ?_
  unfold logVValue
  ipra_congr (qmul (qmul (contourStep (var 0)) qone)
      (logDerivative (var 1) (centered (var 2) (var 3) (var 0) (var 4) (var 5))) : PTm 6)
    with [a.sndE, b.sndE, a.fstE, .eqRefl x, .eqRefl j, b.fstE] using [logData]

/-- The exact root product has positive norm numerator at every node of a horizontal side. -/
def nonvanishingH (J S U R N leading a b m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    le one (normNumerator (GaussianRationalHorner.evaluate
      (rootPolynomial (Syn.shift R) (Syn.shift N) (Syn.shift leading))
      (centered (Syn.shift J) (Syn.shift a+var 0) (Syn.shift S) (Syn.shift b) (Syn.shift U)))))

/-- The exact root product has positive norm numerator at every node of a vertical side. -/
def nonvanishingV (J S U R N leading a b m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    le one (normNumerator (GaussianRationalHorner.evaluate
      (rootPolynomial (Syn.shift R) (Syn.shift N) (Syn.shift leading))
      (centered (Syn.shift J) (Syn.shift b) (Syn.shift S) (Syn.shift a+var 0) (Syn.shift U)))))

theorem log_row_h (J S U R N leading a b m : PTm n)
    (h : Γ ⊢[PRAAx] nonvanishingH J S U R N leading a b m) :
    Γ ⊢[PRAAx] logRowH logHorizontalF J S U R N leading a b
      (logData J S U (rootPolynomial R N leading)) m := by
  refine .allI (.impI (.andI (.impE h.allOpen.wk Prf.hyp0) ?_))
  simpa only [Syn.shift, subst_logData, rootPolynomial, GaussianRationalCoefficientScaling.subst_scaled,
    GaussianRationalReconstruction.subst_reconstruct] using
    log_horizontal_at (Γ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) (Syn.shift a+var 0) (Syn.shift b)
      (Syn.shift J) (Syn.shift S) (Syn.shift U)
      (rootPolynomial (Syn.shift R) (Syn.shift N) (Syn.shift leading))

theorem log_row_v (J S U R N leading a b m : PTm n)
    (h : Γ ⊢[PRAAx] nonvanishingV J S U R N leading a b m) :
    Γ ⊢[PRAAx] logRowV logVerticalF J S U R N leading a b
      (logData J S U (rootPolynomial R N leading)) m := by
  refine .allI (.impI (.andI (.impE h.allOpen.wk Prf.hyp0) ?_))
  simpa only [Syn.shift, subst_logData, rootPolynomial, GaussianRationalCoefficientScaling.subst_scaled,
    GaussianRationalReconstruction.subst_reconstruct] using
    log_vertical_at (Γ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) (Syn.shift b) (Syn.shift a+var 0)
      (Syn.shift J) (Syn.shift S) (Syn.shift U)
      (rootPolynomial (Syn.shift R) (Syn.shift N) (Syn.shift leading))

/-- The rectangle sum of `P'/P` for the exact root product `P = leading · ∏_i (X − R_i)` is within
`5 · length R / T` of the number of roots inside the rectangle times the full turn, if no root lies
on a side line and `P` does not vanish at the nodes. -/
theorem rectangle_log_derivative_rows_count (J S L U Rheight R F H Q N t z T leading : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (off : Γ ⊢[PRAAx] offSides J S L U R) (caps : Γ ⊢[PRAAx] capped J S U R H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t))
    (bottom : Γ ⊢[PRAAx] nonvanishingH J (commonMesh F R*S) (commonMesh F R*U) R (length R) leading
      (meshLeft F R L) zero (meshWidth F R S L))
    (top : Γ ⊢[PRAAx] nonvanishingH J (commonMesh F R*S) (commonMesh F R*U) R (length R) leading
      (meshLeft F R L) (zero+meshHeight F R U) (meshWidth F R S L))
    (right : Γ ⊢[PRAAx] nonvanishingV J (commonMesh F R*S) (commonMesh F R*U) R (length R) leading
      zero (meshLeft F R L+meshWidth F R S L) (meshHeight F R U))
    (left : Γ ⊢[PRAAx] nonvanishingV J (commonMesh F R*S) (commonMesh F R*U) R (length R) leading
      zero (meshLeft F R L) (meshHeight F R U)) :
    Γ ⊢[PRAAx] distanceBounded
      (rectangle logHorizontalF logVerticalF (meshLeft F R L) zero
        (logData J (commonMesh F R*S) (commonMesh F R*U) (rootPolynomial R (length R) leading))
        (meshWidth F R S L) (meshHeight F R U))
      (natScale (crossingCount J S L U R) (ap2 fullTurnName t z)) (num 5*length R) T :=
  rectangle_log_derivative_count J S L U Rheight R F H Q N t z T leading logHorizontalF logVerticalF _
    hS hL hU hF hT off caps hN hM hm hp
    (log_row_h _ _ _ _ _ _ _ _ _ bottom) (log_row_h _ _ _ _ _ _ _ _ _ top)
    (log_row_v _ _ _ _ _ _ _ _ _ right) (log_row_v _ _ _ _ _ _ _ _ _ left)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountLogRows
