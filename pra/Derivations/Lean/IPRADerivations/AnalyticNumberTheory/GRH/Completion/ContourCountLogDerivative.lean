import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountContradiction
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative

/-!
# The rectangle count identity for the logarithmic derivative of an exact root product

`rootPolynomial R N leading` is the coefficient list of `P = leading · ∏_{i<N} (X − R_i)`
(`GaussianRationalReconstruction.reconstruct`, scaled), and `logDerivative C z` is `P'(z)/P(z)`
computed from a coefficient list by the two Horner programs.

* `list_node_root_sum`, `horizontal_list_node`, `vertical_list_node`: the sample of the row of
  the list of poles (`ContourCountRows.listF`) at a node `z` is the mesh weight times
  `GaussianRationalRootLogDerivative.rootSum R N z = Σ_{i<N} 1/(z − R_i)`. No hypothesis.
* `horizontal_node_log_derivative`, `vertical_node_log_derivative`: at a node where the norm
  numerator of `P(z)` is positive, that sample is the mesh weight times `P'(z)/P(z)`
  (`GaussianRationalRootLogDerivative.scaled_log_derivative`).
* `logRowH f' …`, `logRowV g' …`: a row `f'` (`g'`) is a row of `P'/P` on a horizontal
  (vertical) side: at every node of the side the norm numerator of `P(z)` is positive and the
  sample is the mesh weight times `P'(z)/P(z)`.
* `rectangle_log_derivative_count`: for rows of `P'/P` on the four sides of the rectangle, with
  `P` the exact root product of the list `R` and `N = length R`, the rectangle sum is within
  `5 · length R / T` of `crossingCount J S L U R · fullTurn`.

Hypotheses of `rectangle_log_derivative_count`: those of
`ContourCountRoots.rectangle_root_count` (`offSides`, `capped` and the costs), and the four
formulas `logRowH`/`logRowV`. The module does not construct such rows and does not prove that
`P` has no zero at the nodes (it follows from `offSides` in the standard model, but is not derived
here).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountLogDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul qzero subst_qmul)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal qone subst_qone normNumerator)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right)
open GaussianRationalCoefficientScaling (qmul_add scaled)
open GaussianRationalReconstruction (reconstruct)
open GaussianRationalRootLogDerivative (rootBody rootSum subst_rootSum term_at scaled_log_derivative)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalNaturalScale (natScale)
open GaussianCoefficientNameBounds (unit)
open RetainedRectangleSubdivision (rectangle)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RetainedRightContourRootSum (contourStep subst_contourStep)
open RetainedInteriorWeightedPole (horizontalF verticalF horizontalStep subst_horizontalStep horizontal_at
  vertical_at)
open RetainedRectangleRootSelection (crossingCount)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open CharacterMachinFullTurnName (fullTurnName)
open ContourCountRows (listF meshData poleData subst_meshData subst_poleData pole_data_at list_zero list_succ)
open ContourCountRoots (commonMesh offSides capped)
open ContourCountAgreement (nodesAgree)
open ContourCountContradiction (meshLeft meshWidth meshHeight rootDatum rectangle_row_count)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The coefficient list of the exact root product `leading · ∏_{i<N} (X − R_i)`. -/
abbrev rootPolynomial (R N leading : PTm n) : PTm n := scaled (reconstruct R N N) leading

/-- `P'(z)/P(z)` for the polynomial with coefficient list `C`. -/
def logDerivative (C z : PTm n) : PTm n :=
  qmul (GaussianRationalHornerDerivative.evaluate C z) (reciprocal (GaussianRationalHorner.evaluate C z))

/-- The logarithmic derivative of the exact root product is the sum of the simple poles, wherever
the norm numerator of the value is positive. -/
theorem log_derivative_root_sum (R N leading z : PTm n)
    (hden : Γ ⊢[PRAAx] le one
      (normNumerator (GaussianRationalHorner.evaluate (rootPolynomial R N leading) z))) :
    Γ ⊢[PRAAx] logDerivative (rootPolynomial R N leading) z ≐ rootSum R N z :=
  scaled_log_derivative R N z leading hden

/-! ## The samples of the row of the list -/

/-- Every pole of the list has the sample `c/(z − R_i)` of the row `f` at the node `(x, b)`. -/
def poleSamples (f : PR 3) (x b P c R z : PTm n) : Fm PTm n :=
  .all (ap3 f (Syn.shift x) (Syn.shift b) (poleData (Syn.shift P) (var 0)) ≐
    qmul (Syn.shift c) (reciprocal (qsub (Syn.shift z) (entry (Syn.shift R) (var 0)))))

private def nodeLaw (f : PR 3) (x b P c R z N : PTm n) : Fm PTm n :=
  ap3 (listF f) x b (pairT N P) ≐ qmul c (rootSum R N z)

ipra_subst nodeLaw

private theorem node_law_zero (f : PR 3) (x b P c R z : PTm n) :
    Γ ⊢[PRAAx] nodeLaw f x b P c R z zero :=
  (list_zero f x b P).eqTrans
    ((qmul_congr (.eqRefl c) (GaussianRationalFiniteSum.sum_zero rootBody (pairT R z))).eqTrans
      (qmul_zero_right c)).eqSymm

private theorem node_law_succ (f : PR 3) (x b P c R z N : PTm n)
    (pole : Γ ⊢[PRAAx] ap3 f x b (poleData P N) ≐ qmul c (reciprocal (qsub z (entry R N))))
    (ih : Γ ⊢[PRAAx] nodeLaw f x b P c R z N) : Γ ⊢[PRAAx] nodeLaw f x b P c R z (succ N) := by
  have rs : Γ ⊢[PRAAx] rootSum R (succ N) z ≐ qadd (rootSum R N z) (reciprocal (qsub z (entry R N))) :=
    (GaussianRationalFiniteSum.sum_succ rootBody N (pairT R z)).eqTrans
      (qadd_congr (.eqRefl _) (term_at R z N))
  exact (list_succ f x b N P).eqTrans ((qadd_congr ih pole).eqTrans
    ((qmul_add c _ _).eqSymm.eqTrans (qmul_congr (.eqRefl c) rs.eqSymm)))

/-- The sample of the row of the list at a node is `c · Σ_{i<N} 1/(z − R_i)`, if every pole has
the sample `c/(z − R_i)` there. -/
theorem list_node_root_sum (f : PR 3) (x b P c R z N : PTm n)
    (h : Γ ⊢[PRAAx] poleSamples f x b P c R z) :
    Γ ⊢[PRAAx] ap3 (listF f) x b (pairT N P) ≐ qmul c (rootSum R N z) := by
  have all : Γ ⊢[PRAAx] .all (nodeLaw f (Syn.shift x) (Syn.shift b) (Syn.shift P) (Syn.shift c)
      (Syn.shift R) (Syn.shift z) (var 0)) := by
    ipra_qfind [subst_nodeLaw]
    · exact node_law_zero f x b P c R z
    · exact node_law_succ f _ _ _ _ _ _ _ h.allOpen.wk Prf.hyp0
  change Γ ⊢[PRAAx] nodeLaw f x b P c R z N
  simpa only [subst_nodeLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

theorem horizontal_pole_node (J S U R x j k : PTm n) :
    Γ ⊢[PRAAx] ap3 horizontalF x j (poleData (meshData J S U R) k) ≐
      qmul (qmul (horizontalStep S) qone) (reciprocal (qsub (centered J x S j U) (entry R k))) :=
  (congrAp3 horizontalF (.eqRefl x) (.eqRefl j) (pole_data_at J S U R k)).eqTrans
    (horizontal_at x j J S U (entry R k) qone)

theorem vertical_pole_node (J S U R x j k : PTm n) :
    Γ ⊢[PRAAx] ap3 verticalF j x (poleData (meshData J S U R) k) ≐
      qmul (qmul (contourStep S) qone) (reciprocal (qsub (centered J x S j U) (entry R k))) :=
  (congrAp3 verticalF (.eqRefl j) (.eqRefl x) (pole_data_at J S U R k)).eqTrans
    (vertical_at x j J S U (entry R k) qone)

/-- The horizontal row of the list samples the horizontal weight times `Σ_{i<N} 1/(z − R_i)`. -/
theorem horizontal_list_node (J S U R N x j : PTm n) :
    Γ ⊢[PRAAx] ap3 (listF horizontalF) x j (pairT N (meshData J S U R)) ≐
      qmul (qmul (horizontalStep S) qone) (rootSum R N (centered J x S j U)) := by
  apply list_node_root_sum
  refine .allI ?_
  simpa only [Syn.shift, subst_meshData, subst_qmul, subst_horizontalStep, subst_qone, subst_centered] using
    horizontal_pole_node (Γ := Γ.map Fm.shift) (Syn.shift J) (Syn.shift S) (Syn.shift U) (Syn.shift R)
      (Syn.shift x) (Syn.shift j) (var 0)

/-- The vertical row of the list samples the vertical weight times `Σ_{i<N} 1/(z − R_i)`. -/
theorem vertical_list_node (J S U R N x j : PTm n) :
    Γ ⊢[PRAAx] ap3 (listF verticalF) j x (pairT N (meshData J S U R)) ≐
      qmul (qmul (contourStep S) qone) (rootSum R N (centered J x S j U)) := by
  apply list_node_root_sum
  refine .allI ?_
  simpa only [Syn.shift, subst_meshData, subst_qmul, subst_contourStep, subst_qone, subst_centered] using
    vertical_pole_node (Γ := Γ.map Fm.shift) (Syn.shift J) (Syn.shift S) (Syn.shift U) (Syn.shift R)
      (Syn.shift x) (Syn.shift j) (var 0)

/-- At a node where `P` has positive norm numerator, the horizontal row of the list of the roots
of `P` samples the horizontal weight times `P'/P`. -/
theorem horizontal_node_log_derivative (J S U R N leading x j : PTm n)
    (hden : Γ ⊢[PRAAx] le one (normNumerator
      (GaussianRationalHorner.evaluate (rootPolynomial R N leading) (centered J x S j U)))) :
    Γ ⊢[PRAAx] ap3 (listF horizontalF) x j (pairT N (meshData J S U R)) ≐
      qmul (qmul (horizontalStep S) qone)
        (logDerivative (rootPolynomial R N leading) (centered J x S j U)) :=
  (horizontal_list_node J S U R N x j).eqTrans
    (qmul_congr (.eqRefl _) (log_derivative_root_sum R N leading _ hden).eqSymm)

/-- The same on a vertical side. -/
theorem vertical_node_log_derivative (J S U R N leading x j : PTm n)
    (hden : Γ ⊢[PRAAx] le one (normNumerator
      (GaussianRationalHorner.evaluate (rootPolynomial R N leading) (centered J x S j U)))) :
    Γ ⊢[PRAAx] ap3 (listF verticalF) j x (pairT N (meshData J S U R)) ≐
      qmul (qmul (contourStep S) qone)
        (logDerivative (rootPolynomial R N leading) (centered J x S j U)) :=
  (vertical_list_node J S U R N x j).eqTrans
    (qmul_congr (.eqRefl _) (log_derivative_root_sum R N leading _ hden).eqSymm)

/-! ## Rows of the logarithmic derivative -/

/-- `f'` with datum `u'` is a row of `P'/P` on the horizontal side with first abscissa index `a`,
ordinate index `b` and `m` cells: `P` has positive norm numerator at every node and the sample
there is the horizontal weight times `P'(z)/P(z)`. -/
def logRowH (f' : PR 3) (J S U R N leading a b u' m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    (le one (normNumerator (GaussianRationalHorner.evaluate
        (rootPolynomial (Syn.shift R) (Syn.shift N) (Syn.shift leading))
        (centered (Syn.shift J) (Syn.shift a+var 0) (Syn.shift S) (Syn.shift b) (Syn.shift U)))) ⋏
      (ap3 f' (Syn.shift a+var 0) (Syn.shift b) (Syn.shift u') ≐
        qmul (qmul (horizontalStep (Syn.shift S)) qone)
          (logDerivative (rootPolynomial (Syn.shift R) (Syn.shift N) (Syn.shift leading))
            (centered (Syn.shift J) (Syn.shift a+var 0) (Syn.shift S) (Syn.shift b) (Syn.shift U))))))

/-- `g'` with datum `u'` is a row of `P'/P` on the vertical side with first ordinate index `a`,
abscissa index `b` and `m` cells. -/
def logRowV (g' : PR 3) (J S U R N leading a b u' m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    (le one (normNumerator (GaussianRationalHorner.evaluate
        (rootPolynomial (Syn.shift R) (Syn.shift N) (Syn.shift leading))
        (centered (Syn.shift J) (Syn.shift b) (Syn.shift S) (Syn.shift a+var 0) (Syn.shift U)))) ⋏
      (ap3 g' (Syn.shift a+var 0) (Syn.shift b) (Syn.shift u') ≐
        qmul (qmul (contourStep (Syn.shift S)) qone)
          (logDerivative (rootPolynomial (Syn.shift R) (Syn.shift N) (Syn.shift leading))
            (centered (Syn.shift J) (Syn.shift b) (Syn.shift S) (Syn.shift a+var 0) (Syn.shift U))))))

private theorem equal_distance {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] distanceBounded a b zero one :=
  distance_congr (.eqRefl a) h (.eqRefl _) (.eqRefl _)
    (GaussianRationalReciprocal.bound_congr (GaussianCoefficientNormOrder.qsub_self a).eqSymm
      (.eqRefl _) (.eqRefl _) (GaussianMonicResidualRadius.zero_bounded zero one (le_refl one)))

/-- A horizontal row of `P'/P` agrees exactly with the row of the list of the roots of `P`. -/
theorem log_row_agrees_h (f' : PR 3) (J S U R N leading a b u' m : PTm n)
    (h : Γ ⊢[PRAAx] logRowH f' J S U R N leading a b u' m) :
    Γ ⊢[PRAAx] nodesAgree (listF horizontalF) f' a b (pairT N (meshData J S U R)) u' m zero one := by
  refine .allI (.impI ?_)
  have here := Prf.impE h.allOpen.wk Prf.hyp0
  have node := horizontal_node_log_derivative (Syn.shift J) (Syn.shift S) (Syn.shift U) (Syn.shift R)
    (Syn.shift N) (Syn.shift leading) (Syn.shift a+var 0) (Syn.shift b) here.andE₁
  simpa only [Syn.shift, subst_pairT, subst_meshData, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using equal_distance (node.eqTrans here.andE₂.eqSymm)

/-- A vertical row of `P'/P` agrees exactly with the row of the list of the roots of `P`. -/
theorem log_row_agrees_v (g' : PR 3) (J S U R N leading a b u' m : PTm n)
    (h : Γ ⊢[PRAAx] logRowV g' J S U R N leading a b u' m) :
    Γ ⊢[PRAAx] nodesAgree (listF verticalF) g' a b (pairT N (meshData J S U R)) u' m zero one := by
  refine .allI (.impI ?_)
  have here := Prf.impE h.allOpen.wk Prf.hyp0
  have node := vertical_node_log_derivative (Syn.shift J) (Syn.shift S) (Syn.shift U) (Syn.shift R)
    (Syn.shift N) (Syn.shift leading) (Syn.shift b) (Syn.shift a+var 0) here.andE₁
  simpa only [Syn.shift, subst_pairT, subst_meshData, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using equal_distance (node.eqTrans here.andE₂.eqSymm)

/-- The rectangle sum of rows of `P'/P`, for the exact root product `P` of the list `R`, is within
`5 · length R / T` of the number of roots inside the rectangle times the full turn. -/
theorem rectangle_log_derivative_count (J S L U Rheight R F H Q N t z T leading : PTm n)
    (f' g' : PR 3) (u' : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (off : Γ ⊢[PRAAx] offSides J S L U R) (caps : Γ ⊢[PRAAx] capped J S U R H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t))
    (bottom : Γ ⊢[PRAAx] logRowH f' J (commonMesh F R*S) (commonMesh F R*U) R (length R) leading
      (meshLeft F R L) zero u' (meshWidth F R S L))
    (top : Γ ⊢[PRAAx] logRowH f' J (commonMesh F R*S) (commonMesh F R*U) R (length R) leading
      (meshLeft F R L) (zero+meshHeight F R U) u' (meshWidth F R S L))
    (right : Γ ⊢[PRAAx] logRowV g' J (commonMesh F R*S) (commonMesh F R*U) R (length R) leading
      zero (meshLeft F R L+meshWidth F R S L) u' (meshHeight F R U))
    (left : Γ ⊢[PRAAx] logRowV g' J (commonMesh F R*S) (commonMesh F R*U) R (length R) leading
      zero (meshLeft F R L) u' (meshHeight F R U)) :
    Γ ⊢[PRAAx] distanceBounded
      (rectangle f' g' (meshLeft F R L) zero u' (meshWidth F R S L) (meshHeight F R U))
      (natScale (crossingCount J S L U R) (ap2 fullTurnName t z)) (num 5*length R) T := by
  have main := rectangle_row_count J S L U Rheight R F H Q N t z T f' g' u' zero one zero
    hS hL hU hF hT off caps hN hM hm hp (le_refl one)
    (log_row_agrees_h f' J _ _ R (length R) leading _ _ u' _ bottom)
    (log_row_agrees_h f' J _ _ R (length R) leading _ _ u' _ top)
    (log_row_agrees_v g' J _ _ R (length R) leading _ _ u' _ right)
    (log_row_agrees_v g' J _ _ R (length R) leading _ _ u' _ left)
    (le_of_eq_add (d := zero) (by ipra_ring))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) main

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountLogDerivative
