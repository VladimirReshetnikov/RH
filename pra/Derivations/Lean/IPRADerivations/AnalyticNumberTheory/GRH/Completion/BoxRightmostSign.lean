import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BoxRightmostSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterReference

/-!
# The real sign test at the rightmost root of the box

`RealClusterRightmost.rightmost` searches the WHOLE list, so `RealClusterPoint.real_sign_rightmost_at`
asks the rightmost root of the whole list to be real up to `1/(2G)`; a list of a chart contains
nonreal roots, possibly with larger real parts. Here the search is restricted to the box
`|im (y − r)| ≤ H/S` about a REAL point `y` (`RationalGaussianEmbedding.axis y`), by
`BoxRightmostSearch.boxRightmost`, and the test is run at

  `boxPoint R K y H S G = re R_k + 1/(2G)`,   `k = boxRightmost R K y H S`

(`RealClusterPoint.pointRight`; in the reference proof, a real `x > a` near the abscissa `a`,
`Lib/Analytic/Landau.lean`, lines 194–199 and 237–243). If the box is not empty
(`boxFlag R K y H S = 1`), `2·G·H ≤ S` and `D/E ≤ H/S`:

* `within_of_in_box`, `small_of_in_box`: a root in the box has `|im r| ≤ H/S`, hence
  `2·G·|im r| ≤ 1` (`RealClusterPoint.imaginarySmall`);
* `point_axis`: the point `re r + 1/(2G)` is real;
* `box_point_conditions`: the three conditions of `RealClusterCone.cone_reciprocal_lower` for
  `boxPoint − R_k`;
* `all_left_in_box`: every root `R_i`, `i ≤ K`, in the box is to the left of the point:
  `re (boxPoint − R_i) ≥ 0`;
* `box_right_separated`: `RealClusterDominance.rightSeparated` at the point with the distance
  `D/E`: a root to the right of the point is outside the box, hence at distance `> H/S ≥ D/E`
  from the real point;
* `real_sign_box_roots`: the real sign test for clustered roots
  (`RealClusterTest.real_sign_cluster_roots`) at the point; `real_sign_box`: the same for the
  model of the reference formula, in the shape of
  `RealClusterReference.real_sign_cluster_of_reference`.

In both tests `rightCount Ru (length Ru) boxPoint` counts roots outside the box only (the roots in
the box are to the left of the point, `all_left_in_box`); the budget is stated with this term.

Hypotheses of the two tests: `1 ≤ G`, `1 ≤ S`, `1 ≤ D`, `1 ≤ E`, `length Ru = K + 1`, `axis y`,
`2·G·H ≤ S`, `D·S ≤ E·H`, the flag of the box equal to one, and the hypotheses of the cluster
test on the window, the model at `boxPoint`, the twisted sum and the budget (for the reference
model: those of `real_sign_cluster_of_reference` on the point `boxPoint`, `b`, `K`, `κ`). None of
them is proved here. Not proved: a bound of `rightCount` by the number of roots outside the box.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostSign

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArgmin (rationalLE rationalEq)
open RationalGaussianEmbedding (axis scalarZero scalar_zero_represents embed_axis axis_add)
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalHorner (canonical ofGaussian ofGaussian_represents)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticBounds (add_monotone)
open GaussianPositiveRealArithmetic (sign positive)
open RealSignTest (modelAt)
open ReferenceModelAlgebra (referenceModel)
open RealClusterSign (difference_sign)
open RealClusterCone (realPositive inCone realWithin sign_of_positive)
open RealClusterDominance (rightCount rightSeparated)
open RealClusterTest (real_sign_cluster_roots)
open RealClusterRightmost (order_of_difference_sign)
open RealClusterPoint (pointRight imaginarySmall point_conditions)
open RealClusterReference (real_sign_cluster_of_reference)
open BoxRightmostGap (sizeWithin size_within_congr size_within_of_scale imaginary_difference
  rational_eq_symm rational_eq_trans rational_eq_of_eq eq_of_representations apart_of_outside)
open BoxRightmostSearch (inBox in_box_or_not boxRightmost boxFlag box_rightmost_bound
  box_rightmost_point box_rightmost_of_flag)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ## The imaginary part of a root in a box about a real height -/

/-- `|0 − s| = |s|`, cleared. -/
theorem negative_scale (s : PTm n) :
    Γ ⊢[PRAAx] denominatorOf s * zabs (numeratorOf
        (RationalArithmetic.add scalarZero (RationalArithmetic.negative s))) ≐
      denominatorOf (RationalArithmetic.add scalarZero (RationalArithmetic.negative s)) *
        zabs (numeratorOf s) := by
  have e := ZT.toZ_eq (RationalRepresentations.represents_add (Γ := Γ) scalarZero
    (RationalArithmetic.negative s) _ _ _ _ (scalar_zero_represents one)
    (RationalArithmetic.negative_value s))
  have value : ZT.toZ Γ (ZT.ofNat (denominatorOf s) * numeratorOf
        (RationalArithmetic.add scalarZero (RationalArithmetic.negative s))) =
      ZT.toZ Γ (-(ZT.ofNat (denominatorOf
        (RationalArithmetic.add scalarZero (RationalArithmetic.negative s))) * numeratorOf s)) := by
    simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat] at e ⊢
    ipra_simps
    linear_combination -e
  exact (zabs_scale _ _).eqSymm.eqTrans ((zabs_congr value).eqTrans
    ((Foundations.GapDecision.zabs_neg _).eqTrans (zabs_scale _ _)))

/-- A root in the box about a real height has `|im r| ≤ H/S`. -/
theorem within_of_in_box (y r H S : PTm n) (hy : Γ ⊢[PRAAx] axis y)
    (hbox : Γ ⊢[PRAAx] inBox y r H S) : Γ ⊢[PRAAx] sizeWithin (sndT r) H S := by
  have hy' : Γ ⊢[PRAAx] rationalEq (sndT y) scalarZero := hy
  have e1 : Γ ⊢[PRAAx] rationalEq
      (RationalArithmetic.add (sndT y) (RationalArithmetic.negative (sndT r)))
      (RationalArithmetic.add scalarZero (RationalArithmetic.negative (sndT r))) :=
    RationalArgmin.antisymm
      (add_monotone _ _ _ _ (RationalArgmin.eq_le hy') (RationalArgmin.reflexive _))
      (add_monotone _ _ _ _ (RationalArgmin.eq_le (rational_eq_symm hy'))
        (RationalArgmin.reflexive _))
  have hbox' : Γ ⊢[PRAAx] sizeWithin (sndT (qsub y r)) H S := hbox
  exact size_within_of_scale _ (sndT r) H S (negative_scale (sndT r))
    (size_within_congr _ _ H S
      (rational_eq_trans (rational_eq_of_eq (imaginary_difference y r)) e1) hbox')

/-- A root in the box about a real height, with `2·G·H ≤ S`, has `2·G·|im r| ≤ 1`. -/
theorem small_of_in_box (y r H S G : PTm n) (hy : Γ ⊢[PRAAx] axis y)
    (hS : Γ ⊢[PRAAx] le one S) (hGS : Γ ⊢[PRAAx] le ((G + G) * H) S)
    (hbox : Γ ⊢[PRAAx] inBox y r H S) : Γ ⊢[PRAAx] imaginarySmall r G := by
  have w : Γ ⊢[PRAAx] le (S * zabs (numeratorOf (sndT r))) (H * denominatorOf (sndT r)) :=
    within_of_in_box y r H S hy hbox
  refine Common.mul_cancel_le hS ?_
  show Γ ⊢[PRAAx] le (S * ((G + G) * zabs (numeratorOf (sndT r)))) (S * denominatorOf (sndT r))
  ipra_le (𝔞 G + 𝔞 G) * sl w + 𝔞 (denominatorOf (sndT r)) * sl hGS

/-! ## The point to the right of the rightmost root of the box -/

/-- The point `re r + 1/(2G)` is real. -/
theorem point_axis (r G : PTm n) (hG : Γ ⊢[PRAAx] le one G) : Γ ⊢[PRAAx] axis (pointRight r G) := by
  have hM : Γ ⊢[PRAAx] le one (G + G) := le_trans hG (le_add_right G G)
  refine axis_add _ _ (embed_axis (fstT r)) ?_
  refine eq_of_representations _ _ _ _ _ _ (ofGaussian_represents oneCode (G + G) hM).andE₂
    (scalar_zero_represents one) hM (le_refl one) ?_
  simp only [GaussianRootAlgebra.im_one, ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

/-- The point `re R_k + 1/(2G)`, `k` the rightmost root of the box. -/
def boxPoint (R K y H S G : PTm n) : PTm n := pointRight (entry R (boxRightmost R K y H S)) G

ipra_subst boxPoint

/-- **The three conditions at the point**, for a nonempty box about a real height with
`2·G·H ≤ S`. -/
theorem box_point_conditions (R K y H S G : PTm n) (hy : Γ ⊢[PRAAx] axis y)
    (hG : Γ ⊢[PRAAx] le one G) (hS : Γ ⊢[PRAAx] le one S)
    (hGS : Γ ⊢[PRAAx] le ((G + G) * H) S) (hflag : Γ ⊢[PRAAx] boxFlag R K y H S ≐ one) :
    Γ ⊢[PRAAx] realPositive (qsub (boxPoint R K y H S G) (entry R (boxRightmost R K y H S))) ⋏
      (inCone (qsub (boxPoint R K y H S G) (entry R (boxRightmost R K y H S))) ⋏
        realWithin (qsub (boxPoint R K y H S G) (entry R (boxRightmost R K y H S))) G) :=
  point_conditions (entry R (boxRightmost R K y H S)) G hG
    (small_of_in_box y _ H S G hy hS hGS (box_rightmost_of_flag R K y H S hflag))

/-- The rightmost root of the box is to the left of the point. -/
theorem box_point_right (R K y H S G : PTm n) (hy : Γ ⊢[PRAAx] axis y)
    (hG : Γ ⊢[PRAAx] le one G) (hS : Γ ⊢[PRAAx] le one S)
    (hGS : Γ ⊢[PRAAx] le ((G + G) * H) S) (hflag : Γ ⊢[PRAAx] boxFlag R K y H S ≐ one) :
    Γ ⊢[PRAAx] rationalLE (fstT (entry R (boxRightmost R K y H S)))
      (fstT (pointRight (entry R (boxRightmost R K y H S)) G)) :=
  order_of_difference_sign _ _
    (sign_of_positive _ (box_point_conditions R K y H S G hy hG hS hGS hflag).andE₁)

/-- **Every root in the box is to the left of the point.** -/
theorem all_left_in_box (R K y H S G i : PTm n) (hy : Γ ⊢[PRAAx] axis y)
    (hG : Γ ⊢[PRAAx] le one G) (hS : Γ ⊢[PRAAx] le one S)
    (hGS : Γ ⊢[PRAAx] le ((G + G) * H) S) (hflag : Γ ⊢[PRAAx] boxFlag R K y H S ≐ one)
    (hi : Γ ⊢[PRAAx] le i K) (hbox : Γ ⊢[PRAAx] inBox y (entry R i) H S) :
    Γ ⊢[PRAAx] sign (fstT (qsub (boxPoint R K y H S G) (entry R i))) :=
  difference_sign _ _ (RationalArgmin.transitive (box_rightmost_point R K y H S i hi hbox)
    (box_point_right R K y H S G hy hG hS hGS hflag))

/-- **The roots to the right of the point are outside the box, at distance `≥ D/E`.** -/
theorem box_right_separated (R K y H S G D E : PTm n) (hy : Γ ⊢[PRAAx] axis y)
    (hG : Γ ⊢[PRAAx] le one G) (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hGS : Γ ⊢[PRAAx] le ((G + G) * H) S) (hDH : Γ ⊢[PRAAx] le (D * S) (E * H))
    (hN : Γ ⊢[PRAAx] le (length R) (succ K))
    (hflag : Γ ⊢[PRAAx] boxFlag R K y H S ≐ one) :
    Γ ⊢[PRAAx] rightSeparated R (length R) (boxPoint R K y H S G) (boxRightmost R K y H S) D E := by
  have hy' : Γ ⊢[PRAAx] rationalEq (sndT y) scalarZero := hy
  have height : Γ ⊢[PRAAx] rationalEq
      (sndT (pointRight (entry R (boxRightmost R K y H S)) G)) (sndT y) :=
    rational_eq_trans (point_axis _ G hG) (rational_eq_symm hy')
  have left := box_point_right R K y H S G hy hG hS hGS hflag
  unfold boxPoint
  ipra_enter [hi, hne, hneg] with [hS, hE, hDH, hN, height, left]
  have hK : _ ⊢[PRAAx] le (var 0) (Syn.shift K) := Order.le_of_lt_succ (lt_of_lt_of_le hi hN)
  exact .orE (in_box_or_not (Syn.shift y) (entry (Syn.shift R) (var 0)) (Syn.shift H) (Syn.shift S))
    (.botE _ (.impE hneg.wk (difference_sign _ _
      (RationalArgmin.transitive (box_rightmost_point _ _ _ _ _ (var 0) hK.wk Prf.hyp0) left.wk))))
    (apart_of_outside _ _ _ _ _ _ _ hE.wk hS.wk hDH.wk height.wk Prf.hyp0)

/-! ## The real sign test -/

/-- **The real sign test at the rightmost root of the box.** `Ru` has `K + 1` entries; the box
`|im (y − r)| ≤ H/S` about the real point `y` is not empty; `2·G·H ≤ S` and `D/E ≤ H/S`. A window
value with nonnegative real part cannot agree with the model
`C − c·(Σ_u 1/(x − r) − Σ_t 1/(x − r))` at `x = boxPoint Ru K y H S G`. -/
theorem real_sign_box_roots (Ru Rt y K X C c ε B Bt T cu cl cv G D E H S : PTm n) (φ : Fm PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hcv : Γ ⊢[PRAAx] le one cv) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le one E) (hG : Γ ⊢[PRAAx] le one G) (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] length Ru ≐ succ K) (hy : Γ ⊢[PRAAx] axis y)
    (hGS : Γ ⊢[PRAAx] le ((G + G) * H) S) (hDH : Γ ⊢[PRAAx] le (D * S) (E * H))
    (hflag : Γ ⊢[PRAAx] boxFlag Ru K y H S ≐ one)
    (window : Γ ⊢[PRAAx] sign (fstT X))
    (agree : Γ ⊢[PRAAx] distanceBounded X (modelAt C c Ru Rt (boxPoint Ru K y H S G)) ε T)
    (regular : Γ ⊢[PRAAx] bounded C B T)
    (factor : Γ ⊢[PRAAx] positive c) (factorUpper : Γ ⊢[PRAAx] bounded c cu cv)
    (factorLower : Γ ⊢[PRAAx] lower c cl cv)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) (boxPoint Ru K y H S G)) Bt T)
    (budget : Γ ⊢[PRAAx] lt
      (((ε + B) * cv + cu * Bt) * D +
        cl * (rightCount Ru (length Ru) (boxPoint Ru K y H S G) * E) * T)
      (cl * G * (T * D))) :
    Γ ⊢[PRAAx] φ :=
  let conditions := box_point_conditions Ru K y H S G hy hG hS hGS hflag
  real_sign_cluster_roots Ru Rt (boxPoint Ru K y H S G) (boxRightmost Ru K y H S) X C c ε B Bt T
    cu cl cv G D E φ hT hcv hD hE
    (lt_congr (.eqRefl _) hN.eqSymm (Order.lt_succ_of_le (box_rightmost_bound Ru K y H S)))
    window agree regular factor factorUpper factorLower conditions.andE₁ conditions.andE₂.andE₁
    conditions.andE₂.andE₂
    (box_right_separated Ru K y H S G D E hy hG hS hE hGS hDH
      (le_congr hN.eqSymm (.eqRefl _) (le_refl (succ K))) hflag)
    twisted budget

/-- **The real sign test for the reference model at the rightmost root of the box.** `Ru` has
`N + 1` entries; the hypotheses on the point are those of
`RealClusterReference.real_sign_cluster_of_reference` at `x = boxPoint Ru N y H S G`; the three
conditions on `x − Ru_k` and the separation of the roots to the right are discharged. -/
theorem real_sign_box (Ru Rt y N X K b κ Q Kn kn m₁ m₂ ε Bt T G D E H S : PTm n) (φ : Fm PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hm₁ : Γ ⊢[PRAAx] le one m₁) (hm₂ : Γ ⊢[PRAAx] le one m₂)
    (hT : Γ ⊢[PRAAx] le one T) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hG : Γ ⊢[PRAAx] le one G) (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] length Ru ≐ succ N) (hy : Γ ⊢[PRAAx] axis y)
    (hGS : Γ ⊢[PRAAx] le ((G + G) * H) S) (hDH : Γ ⊢[PRAAx] le (D * S) (E * H))
    (hflag : Γ ⊢[PRAAx] boxFlag Ru N y H S ≐ one)
    (hxc : Γ ⊢[PRAAx] canonical (boxPoint Ru N y H S G))
    (px : Γ ⊢[PRAAx] positive (boxPoint Ru N y H S G))
    (lx : Γ ⊢[PRAAx] lower (boxPoint Ru N y H S G) one two)
    (p1 : Γ ⊢[PRAAx] positive (qsub qone (boxPoint Ru N y H S G)))
    (l1 : Γ ⊢[PRAAx] lower (qsub qone (boxPoint Ru N y H S G)) one m₂)
    (lb : Γ ⊢[PRAAx] lower (qsub (boxPoint Ru N y H S G) b) one m₁)
    (hK : Γ ⊢[PRAAx] bounded K Kn one) (hκ : Γ ⊢[PRAAx] bounded κ kn one)
    (window : Γ ⊢[PRAAx] sign (fstT X))
    (agree : Γ ⊢[PRAAx] distanceBounded X
      (referenceModel K b κ (naturalPoint Q) Ru Rt (boxPoint Ru N y H S G)) ε T)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) (boxPoint Ru N y H S G)) Bt T)
    (budget : Γ ⊢[PRAAx] lt
      ((ε*Q+((Kn*m₁+kn*m₂)*Q+two*m₂)*T+two*m₂*Bt)*D+
        rightCount Ru (length Ru) (boxPoint Ru N y H S G)*E*T)
      (G*(T*D))) :
    Γ ⊢[PRAAx] φ :=
  let conditions := box_point_conditions Ru N y H S G hy hG hS hGS hflag
  real_sign_cluster_of_reference Ru Rt (boxPoint Ru N y H S G) (boxRightmost Ru N y H S) X K b κ Q
    Kn kn m₁ m₂ ε Bt T G D E φ hQ hm₁ hm₂ hT hD hE
    (lt_congr (.eqRefl _) hN.eqSymm (Order.lt_succ_of_le (box_rightmost_bound Ru N y H S)))
    hxc px lx p1 l1 lb hK hκ window agree conditions.andE₁ conditions.andE₂.andE₁
    conditions.andE₂.andE₂
    (box_right_separated Ru N y H S G D E hy hG hS hE hGS hDH
      (le_congr hN.eqSymm (.eqRefl _) (le_refl (succ N))) hflag)
    twisted budget

#print axioms small_of_in_box
#print axioms all_left_in_box
#print axioms box_right_separated
#print axioms real_sign_box_roots
#print axioms real_sign_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostSign
