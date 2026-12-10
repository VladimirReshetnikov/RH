import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BoxRightmostSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementChainModel

/-!
# A real path to the right of the rightmost root in the box is far from every root

`R` is a list of Gaussian rationals in the coordinate of a chart, `y` a point at the height of the
path (for the stage path of the continuation, `y = r0`, the chart coordinate of `s = 0`: the
centres `σ_t + r0` have the imaginary part of `r0`), `H/S` the half-height of the box
(`BoxRightmostSearch.inBox y r H S`: `|im (y − r)| ≤ H/S`), `e/F ≤ H/S` the separation. For a
centre `c` with `im c = im y`:

* an entry in the box with real part `≤ re b`, where `re (c − b) ≥ e/F`, is at distance `≥ e/F`
  from `c` by its real part (`BoxRightmostGap.apart_of_real_gap`);
* an entry outside the box is at distance `> H/S ≥ e/F` from `c` by its imaginary part
  (`BoxRightmostGap.apart_of_outside`).

In the reference proof this is the half-plane right of the abscissa `a`, which is free of poles
(`Lib/Analytic/Landau.lean`, lines 237–243), and the twist is chosen with no twisted zero in the
box (`New/Reduction/Zeros/Criterion.lean`, `exists_entireL_quadTwist_ne_zero`).

Definitions:

* `boxLeftOf R y b H S`: every entry of `R` in the box has real part `≤ re b`;
* `boxAvoids R y H S`: no entry of `R` is in the box.

Results (`factorsApart R c e F`: `|c − R_i| ≥ e/F` for every `i < length R`,
`TubeMarksNodes.factorsApart`):

* `box_left_of_rightmost`: `boxLeftOf R y (R_k) H S` for `k = boxRightmost R K y H S`, if
  `length R ≤ K + 1`; `box_avoids_of_flag`: `boxAvoids R y H S` if the flag of the box is zero;
  `left_of_avoids`: `boxAvoids` gives `boxLeftOf` for every `b`.
* `left_list_apart`: `boxLeftOf R y b H S` and `re (c − b) ≥ e/F` give `factorsApart R c e F`.
* `box_factors_apart`: `re (c − R_k) ≥ e/F`, `k = boxRightmost R K y H S`, gives
  `factorsApart R c e F`.
* `avoids_apart`, `empty_box_apart`: a list with no entry in the box is separated from every
  centre at the height of `y`, with no gap hypothesis.
* `box_path_apart`, `left_path_apart`, `pole_path_apart`: the monotone versions: if
  `re cT ≤ re c` and the gap holds at `cT`, the separation holds at `c`.
* `centre_apart_of_gaps`: `AgreementChainModel.centreApart rb Ru Rt c e F` (the separation clause
  of `ModelJoinPath.joinStageBody`) from the three gaps at a centre `cT` with `re cT ≤ re c`: the
  gap from the rightmost untwisted root in the box, the gap from an abscissa `b` with no twisted
  root in the box to its right, and the gap from the pole `rb`;
  `centre_apart_of_twist_free`: the same when no twisted root is in the box.

Hypotheses of every theorem: `1 ≤ F`, `1 ≤ S`, `e·S ≤ F·H` (`e/F ≤ H/S`), `im c = im y`
(`rationalEq (sndT c) (sndT y)`), `length R ≤ K + 1` where the search is used, and the gaps
(`BoxRightmostGap.gapAbove`, a decidable inequality of natural numbers). Not proved here: the
gaps at the last centre; `boxLeftOf` or `boxAvoids` for the twisted list (the twist hypothesis);
that the pole `rb` is left of the path (its gap is a hypothesis).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostApart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RationalArgmin (rationalLE rationalEq)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalLowerBounds (lower subst_lower)
open TubeMarksNodes (factorsApart)
open AgreementChainModel (centreApart)
open BoxRightmostGap (gapAbove subst_gapAbove apart_of_real_gap real_gap_mono apart_of_outside)
open BoxRightmostSearch (inBox subst_inBox in_box_or_not boxRightmost subst_boxRightmost boxFlag
  subst_boxFlag box_rightmost_point box_empty_of_flag)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every entry of `R` in the box has real part at most `re b`. -/
def boxLeftOf (R y b H S : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    inBox (Syn.shift y) (entry (Syn.shift R) (var 0)) (Syn.shift H) (Syn.shift S) ⟶
    rationalLE (fstT (entry (Syn.shift R) (var 0))) (fstT (Syn.shift b)))

/-- No entry of `R` is in the box. -/
def boxAvoids (R y H S : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    neg (inBox (Syn.shift y) (entry (Syn.shift R) (var 0)) (Syn.shift H) (Syn.shift S)))

ipra_subst boxLeftOf [Syn.subst_shift, Syn.shift_subst]
ipra_subst boxAvoids [Syn.subst_shift, Syn.shift_subst]

/-! ## The two conditions on a list -/

/-- The rightmost root in the box bounds the real parts of the entries in the box. -/
theorem box_left_of_rightmost (R K y H S : PTm n) (hN : Γ ⊢[PRAAx] le (length R) (succ K)) :
    Γ ⊢[PRAAx] boxLeftOf R y (entry R (boxRightmost R K y H S)) H S := by
  ipra_enter [hi, hbox] with [hN]
  exact box_rightmost_point _ _ _ _ _ (var 0) (Order.le_of_lt_succ (lt_of_lt_of_le hi hN)) hbox

/-- If the flag of the box is zero, no entry is in the box. -/
theorem box_avoids_of_flag (R K y H S : PTm n) (hN : Γ ⊢[PRAAx] le (length R) (succ K))
    (hflag : Γ ⊢[PRAAx] boxFlag R K y H S ≐ zero) : Γ ⊢[PRAAx] boxAvoids R y H S := by
  ipra_enter [hi] with [hN, hflag]
  exact box_empty_of_flag _ _ _ _ _ (var 0) (Order.le_of_lt_succ (lt_of_lt_of_le hi hN)) hflag

/-- A list with no entry in the box has no entry in the box to the right of any abscissa. -/
theorem left_of_avoids (R y b H S : PTm n) (h : Γ ⊢[PRAAx] boxAvoids R y H S) :
    Γ ⊢[PRAAx] boxLeftOf R y b H S :=
  .allI (.impI (.impI (.botE _ (.impE (h.allOpen.wk.wk.impE Prf.hyp1) Prf.hyp0))))

/-! ## The separation of a centre -/

/-- **A centre to the right of every root in the box is far from every root.** -/
theorem left_list_apart (R y b c e F H S : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hS : Γ ⊢[PRAAx] le one S) (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (height : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y))
    (left : Γ ⊢[PRAAx] boxLeftOf R y b H S)
    (gap : Γ ⊢[PRAAx] gapAbove (fstT (qsub c b)) e F) :
    Γ ⊢[PRAAx] factorsApart R c e F := by
  ipra_enter [hi] with [hF, hS, heH, height, gap]
  exact .orE (in_box_or_not (Syn.shift y) (entry (Syn.shift R) (var 0)) (Syn.shift H) (Syn.shift S))
    (apart_of_real_gap _ _ _ _ hF.wk
      (real_gap_mono _ _ _ _ _ _ (RationalArgmin.reflexive _)
        ((left.allOpen.wk.impE hi).wk.impE Prf.hyp0) gap.wk))
    (apart_of_outside _ _ _ _ _ _ _ hF.wk hS.wk heH.wk height.wk Prf.hyp0)

/-- **A centre to the right of the rightmost root in the box is far from every root.** `R` has at
most `K + 1` entries, `k = boxRightmost R K y H S`, `im c = im y`, `re (c − R_k) ≥ e/F` and
`e/F ≤ H/S`. -/
theorem box_factors_apart (R K y c e F H S : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le (length R) (succ K))
    (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (height : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y))
    (gap : Γ ⊢[PRAAx] gapAbove (fstT (qsub c (entry R (boxRightmost R K y H S)))) e F) :
    Γ ⊢[PRAAx] factorsApart R c e F :=
  left_list_apart R y (entry R (boxRightmost R K y H S)) c e F H S hF hS heH height
    (box_left_of_rightmost R K y H S hN) gap

/-- **A list with no entry in the box is far from every centre at the height of the box.** -/
theorem avoids_apart (R y c e F H S : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hS : Γ ⊢[PRAAx] le one S) (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (height : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y))
    (avoids : Γ ⊢[PRAAx] boxAvoids R y H S) :
    Γ ⊢[PRAAx] factorsApart R c e F := by
  ipra_enter [hi] with [hF, hS, heH, height]
  exact apart_of_outside _ _ _ _ _ _ _ hF hS heH height (avoids.allOpen.wk.impE hi)

/-- The same from the flag of the box. -/
theorem empty_box_apart (R K y c e F H S : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le (length R) (succ K))
    (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (height : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y))
    (hflag : Γ ⊢[PRAAx] boxFlag R K y H S ≐ zero) :
    Γ ⊢[PRAAx] factorsApart R c e F :=
  avoids_apart R y c e F H S hF hS heH height (box_avoids_of_flag R K y H S hN hflag)

/-! ## The monotone versions -/

/-- **Every centre right of a centre with the gap is far from every root.** -/
theorem box_path_apart (R K y c cT e F H S : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le (length R) (succ K))
    (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (height : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y))
    (order : Γ ⊢[PRAAx] rationalLE (fstT cT) (fstT c))
    (gap : Γ ⊢[PRAAx] gapAbove (fstT (qsub cT (entry R (boxRightmost R K y H S)))) e F) :
    Γ ⊢[PRAAx] factorsApart R c e F :=
  box_factors_apart R K y c e F H S hF hS hN heH height
    (real_gap_mono c cT _ _ e F order (RationalArgmin.reflexive _) gap)

/-- The same for a list with no entry in the box to the right of `re b`. -/
theorem left_path_apart (R y b c cT e F H S : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hS : Γ ⊢[PRAAx] le one S) (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (height : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y))
    (order : Γ ⊢[PRAAx] rationalLE (fstT cT) (fstT c))
    (left : Γ ⊢[PRAAx] boxLeftOf R y b H S)
    (gap : Γ ⊢[PRAAx] gapAbove (fstT (qsub cT b)) e F) :
    Γ ⊢[PRAAx] factorsApart R c e F :=
  left_list_apart R y b c e F H S hF hS heH height left
    (real_gap_mono c cT b b e F order (RationalArgmin.reflexive _) gap)

/-- The same for one point (a pole). -/
theorem pole_path_apart (c cT rb e F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (order : Γ ⊢[PRAAx] rationalLE (fstT cT) (fstT c))
    (gap : Γ ⊢[PRAAx] gapAbove (fstT (qsub cT rb)) e F) :
    Γ ⊢[PRAAx] lower (qsub c rb) e F :=
  apart_of_real_gap c rb e F hF
    (real_gap_mono c cT rb rb e F order (RationalArgmin.reflexive _) gap)

/-- **The separations of a centre of the path from the two root lists and the pole**, from the
gaps at a centre `cT` to its left. -/
theorem centre_apart_of_gaps (rb Ru Rt K y b c cT e F H S : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le (length Ru) (succ K))
    (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (height : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y))
    (order : Γ ⊢[PRAAx] rationalLE (fstT cT) (fstT c))
    (gapU : Γ ⊢[PRAAx] gapAbove (fstT (qsub cT (entry Ru (boxRightmost Ru K y H S)))) e F)
    (leftT : Γ ⊢[PRAAx] boxLeftOf Rt y b H S)
    (gapT : Γ ⊢[PRAAx] gapAbove (fstT (qsub cT b)) e F)
    (gapB : Γ ⊢[PRAAx] gapAbove (fstT (qsub cT rb)) e F) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt c e F :=
  .andI (box_path_apart Ru K y c cT e F H S hF hS hN heH height order gapU)
    (.andI (left_path_apart Rt y b c cT e F H S hF hS heH height order leftT gapT)
      (pole_path_apart c cT rb e F hF order gapB))

/-- The same when no twisted root is in the box: no gap is asked of the twisted list. -/
theorem centre_apart_of_twist_free (rb Ru Rt K y c cT e F H S : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] le (length Ru) (succ K)) (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (height : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y))
    (order : Γ ⊢[PRAAx] rationalLE (fstT cT) (fstT c))
    (gapU : Γ ⊢[PRAAx] gapAbove (fstT (qsub cT (entry Ru (boxRightmost Ru K y H S)))) e F)
    (avoidsT : Γ ⊢[PRAAx] boxAvoids Rt y H S)
    (gapB : Γ ⊢[PRAAx] gapAbove (fstT (qsub cT rb)) e F) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt c e F :=
  .andI (box_path_apart Ru K y c cT e F H S hF hS hN heH height order gapU)
    (.andI (avoids_apart Rt y c e F H S hF hS heH height avoidsT)
      (pole_path_apart c cT rb e F hF order gapB))

#print axioms box_factors_apart
#print axioms avoids_apart
#print axioms box_path_apart
#print axioms centre_apart_of_gaps
#print axioms centre_apart_of_twist_free

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostApart
