import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LastCentreStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BoxRightmostSign

/-!
# The geometry of the real sign test at the last centre of the stage path

## The reference argument

`Lib/Analytic/Landau.lean`, lines 194–199: the sign of the residue at the real point `a` is read
at real `x > a` near `a`. Here `x` is a centre `c` of the stage path, `ρ` the rightmost root of
the untwisted list in a box about the height of the path, and "near" is quantitative: the centre
has the gap `re (c − ρ) ≥ e/F`, and the next centre `c′` (one step `sn/sd` to the left) fails it.

## The three conditions of `RealClusterCone.cone_reciprocal_lower` for `q = c − ρ`

* `positive_of_gap`: `re q ≥ e/F`, `e ≥ 1` give `re q > 0` (`realPositive`);
* `cone_of_gap`: `re q ≥ e/F`, `|im q| ≤ h/s` and `h/s ≤ e/F` give `|im q| ≤ re q` (`inCone`);
* `within_of_step`: `re q ≤ p′ + sn/sd`, `¬ p′ ≥ e/F` and

      `2·G·(e·sd + sn·F) ≤ F·sd`,   that is   `2·G·(e/F + sn/sd) ≤ 1`,

  give `2·G·re q ≤ 1` (`realWithin`): `re q < e/F + sn/sd`;
* `centre_conditions`: the three together, for a centre `c` at the height of `y`
  (`im c = im y`) and `|im (y − ρ)| ≤ h/s`.

For the stage path `c(t,x) = σ_t + r0` (`ModelJoinPath.joinCentre`) the step is
`sn/sd = (u·w)/(w·2v′) = u/(2v′)` (`LastCentreStage.join_gap_upper`), so the admissible scale is

      `2·G·(e·2v′ + u·F) ≤ F·2v′`   (`join_scale_budget`),

and for the gap `e/F = 64·u/v′` of the reach of the continuation it is exactly
`129·G·u ≤ v′` (`scale_of_units`): `G ≤ v′/(129·u)`, `re q < 64.5·u/v′`.

* `join_stage_conditions`: the three conditions at the centre of a stage `t` with the gap whose
  successor fails the gap; `last_stage_conditions`: the same at `LastCentreStage.lastStage`.

## The other roots

`k = boxRightmost R K y H S` (`BoxRightmostSearch`), `c` a point at the height of `y` with
`re R_k ≤ re c`:

* `centre_left_in_box`: every `R_i`, `i ≤ K`, in the box is to the left of `c`;
* `centre_right_separated`: `RealClusterDominance.rightSeparated` at `c` with the distance `D/E`,
  `D/E ≤ H/S`: a root to the right of `c` is outside the box;
* `join_left_in_box`, `join_right_separated`: the same at a centre of the stage path, with
  `y = r0`.

The half-height `h/s` of the cone condition and the half-height `H/S` of the box are independent:
`h/s ≤ e/F` is needed for the cone, `D/E ≤ H/S` for the separation. (With `h/s = H/S = e/F` the
budget of the sign test, `rightCount·E < G·D`, would force `rightCount = 0`, because
`G·D/E ≤ (F/(2e))·(H/S) = 1/2`.)

Hypotheses (none proved here): `1 ≤ e`, `1 ≤ F`, `1 ≤ s`, `1 ≤ S`, `1 ≤ E`, `1 ≤ w`, `1 ≤ v′`; the
gap at the stage and its failure at the next stage; `|im (r0 − ρ)| ≤ h/s`, `h·F ≤ e·s`; the scale
inequality; `D·S ≤ E·H`; `length R ≤ K + 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArgmin (rationalLE rationalEq)
open RationalValueBounds (upper)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (sign numerator)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open ChartDictionaryStages (familyDenominator)
open ModelJoinPath (joinCentre)
open RealClusterSign (difference_sign)
open RealClusterCone (realPositive inCone realWithin sign_of_positive)
open RealClusterDominance (rightSeparated)
open RealClusterRightmost (order_of_difference_sign)
open BoxRightmostGap (gapAbove sizeWithin size_within_congr imaginary_difference_eq rational_eq_symm
  apart_of_outside)
open BoxRightmostSearch (inBox in_box_or_not boxRightmost box_rightmost_point)
open BoxRightmostPath (join_centre_height family_denominator_positive)
open LastCentreStage (join_gap_upper lastStage last_stage_gap last_stage_next)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ## The three conditions -/

/-- `re q ≥ e/F` with `e ≥ 1` gives `re q > 0`. -/
theorem positive_of_gap (q e F : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hgap : Γ ⊢[PRAAx] gapAbove (fstT q) e F) : Γ ⊢[PRAAx] realPositive q := by
  have hed := positive_product e (denominatorOf (fstT q)) he
    (RationalArgmin.denominator_positive (Γ := Γ) (fstT q))
  have hgap' : Γ ⊢[PRAAx] le (e * denominatorOf (fstT q) + F * (numeratorOf (fstT q)).neg)
    (F * (numeratorOf (fstT q)).pos) := hgap
  have hlt : Γ ⊢[PRAAx] lt (F * (numeratorOf (fstT q)).neg) (F * (numeratorOf (fstT q)).pos) := by
    show Γ ⊢[PRAAx] le (succ (F * (numeratorOf (fstT q)).neg)) (F * (numeratorOf (fstT q)).pos)
    ipra_le sl hgap' + sl hed
  exact .orE (lt_or_le (numeratorOf (fstT q)).neg (numeratorOf (fstT q)).pos) Prf.hyp0
    (le_lt_absurd _ (mul_le_mul_left F Prf.hyp0) hlt.wk)

/-- `re q ≥ e/F`, `|im q| ≤ h/s` and `h/s ≤ e/F` give `|im q| ≤ re q`. -/
theorem cone_of_gap (q e F h s : PTm n) (he : Γ ⊢[PRAAx] le one e) (hs : Γ ⊢[PRAAx] le one s)
    (hgap : Γ ⊢[PRAAx] gapAbove (fstT q) e F)
    (near : Γ ⊢[PRAAx] sizeWithin (sndT q) h s)
    (hhe : Γ ⊢[PRAAx] le (h * F) (e * s)) : Γ ⊢[PRAAx] inCone q := by
  have hgap' : Γ ⊢[PRAAx] le (e * denominatorOf (fstT q) + F * (numeratorOf (fstT q)).neg)
    (F * (numeratorOf (fstT q)).pos) := hgap
  have near' : Γ ⊢[PRAAx] le (s * zabs (numeratorOf (sndT q))) (h * denominatorOf (sndT q)) := near
  have E := natEq (eq_add_of_le (sign_of_positive q (positive_of_gap q e F he hgap)))
  refine Common.mul_cancel_le (positive_product s e hs he) ?_
  show Γ ⊢[PRAAx] le (s * e * (zabs (numeratorOf (sndT q)) * denominatorOf (fstT q)))
    (s * e * (monus (numeratorOf (fstT q)).pos (numeratorOf (fstT q)).neg *
      denominatorOf (sndT q)))
  ipra_le (𝔞 (monus (numeratorOf (fstT q)).pos (numeratorOf (fstT q)).neg) *
        𝔞 (denominatorOf (sndT q))) * sl hhe +
      (𝔞 h * 𝔞 (denominatorOf (sndT q))) * sl hgap' +
      (𝔞 e * 𝔞 (denominatorOf (fstT q))) * sl near'
    with (𝔞 h * 𝔞 F * 𝔞 (denominatorOf (sndT q))) * E

/-- The strict form of `within_of_step`. -/
theorem within_of_step_lt (q p' e F sn sd G : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hsd : Γ ⊢[PRAAx] le one sd) (hpos : Γ ⊢[PRAAx] sign (fstT q))
    (step : Γ ⊢[PRAAx] upper (fstT q) p' sn sd)
    (hlt : Γ ⊢[PRAAx] lt (F * (numeratorOf p').pos)
      (e * denominatorOf p' + F * (numeratorOf p').neg))
    (hG : Γ ⊢[PRAAx] le ((G + G) * (e * sd + sn * F)) (F * sd)) :
    Γ ⊢[PRAAx] realWithin q G := by
  have E := natEq (eq_add_of_le hpos)
  have step' : Γ ⊢[PRAAx] le
      (sd * ((numeratorOf (fstT q)).pos * denominatorOf p' +
        (numeratorOf p').neg * denominatorOf (fstT q)))
      (sd * ((numeratorOf p').pos * denominatorOf (fstT q) +
          (numeratorOf (fstT q)).neg * denominatorOf p') +
        sn * denominatorOf (fstT q) * denominatorOf p') := step
  refine Common.mul_cancel_le (positive_product _ _ (positive_product F sd hF hsd)
    (RationalArgmin.denominator_positive p')) ?_
  show Γ ⊢[PRAAx] le
    (F * sd * denominatorOf p' *
      ((G + G) * monus (numeratorOf (fstT q)).pos (numeratorOf (fstT q)).neg))
    (F * sd * denominatorOf p' * denominatorOf (fstT q))
  ipra_le 𝔞 (denominatorOf (fstT q)) * 𝔞 (denominatorOf p') * sl hG +
      (𝔞 G + 𝔞 G) * 𝔞 (denominatorOf (fstT q)) * 𝔞 sd * (1 + sl hlt) +
      (𝔞 G + 𝔞 G) * 𝔞 F * sl step'
    with ((𝔞 G + 𝔞 G) * 𝔞 F * 𝔞 sd * 𝔞 (denominatorOf p')) * E

/-- **The scale at a point one step before the gap fails.** If `re q ≥ 0`,
`re q ≤ p′ + sn/sd`, `p′ < e/F` and `2·G·(e/F + sn/sd) ≤ 1`, then `2·G·re q ≤ 1`. -/
theorem within_of_step (q p' e F sn sd G : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hsd : Γ ⊢[PRAAx] le one sd) (hpos : Γ ⊢[PRAAx] sign (fstT q))
    (step : Γ ⊢[PRAAx] upper (fstT q) p' sn sd)
    (next : Γ ⊢[PRAAx] neg (gapAbove p' e F))
    (hG : Γ ⊢[PRAAx] le ((G + G) * (e * sd + sn * F)) (F * sd)) :
    Γ ⊢[PRAAx] realWithin q G :=
  .orE (lt_or_le (F * (numeratorOf p').pos) (e * denominatorOf p' + F * (numeratorOf p').neg))
    (within_of_step_lt q p' e F sn sd G hF.wk hsd.wk hpos.wk step.wk Prf.hyp0 hG.wk)
    (.botE _ (.impE next.wk Prf.hyp0))

/-- **The three conditions at a centre with the gap whose successor fails the gap.** -/
theorem centre_conditions (c c' y ρ e F h s sn sd G : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hs : Γ ⊢[PRAAx] le one s) (hsd : Γ ⊢[PRAAx] le one sd)
    (gap : Γ ⊢[PRAAx] gapAbove (fstT (qsub c ρ)) e F)
    (step : Γ ⊢[PRAAx] upper (fstT (qsub c ρ)) (fstT (qsub c' ρ)) sn sd)
    (next : Γ ⊢[PRAAx] neg (gapAbove (fstT (qsub c' ρ)) e F))
    (height : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y))
    (near : Γ ⊢[PRAAx] sizeWithin (sndT (qsub y ρ)) h s)
    (hhe : Γ ⊢[PRAAx] le (h * F) (e * s))
    (hG : Γ ⊢[PRAAx] le ((G + G) * (e * sd + sn * F)) (F * sd)) :
    Γ ⊢[PRAAx] realPositive (qsub c ρ) ⋏ (inCone (qsub c ρ) ⋏ realWithin (qsub c ρ) G) :=
  have hp := positive_of_gap (qsub c ρ) e F he gap
  .andI hp (.andI
    (cone_of_gap (qsub c ρ) e F h s he hs gap
      (size_within_congr _ _ h s (rational_eq_symm (imaginary_difference_eq c y ρ height)) near)
      hhe)
    (within_of_step (qsub c ρ) (fstT (qsub c' ρ)) e F sn sd G hF hsd (sign_of_positive _ hp) step
      next hG))

/-! ## The stage path -/

/-- **The scale of the stage path.** `2·G·(e·2v′ + u·F) ≤ F·2v′` is the scale inequality for the
step `(u·w)/(w·2v′)`. -/
theorem join_scale_budget (g : Grid) (x e F G : PTm n)
    (hG : Γ ⊢[PRAAx] le
      ((G + G) * (e * (two * scalarAt g.shiftDenominator x) + scalarAt g.shiftNumerator x * F))
      (F * (two * scalarAt g.shiftDenominator x))) :
    Γ ⊢[PRAAx] le
      ((G + G) * (e * familyDenominator g x +
        scalarAt g.shiftNumerator x * scalarAt g.kernelDenominator x * F))
      (F * familyDenominator g x) := by
  unfold familyDenominator
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left (scalarAt g.kernelDenominator x) hG)

/-- **The exact admissible scale for the gap `64·u/v′`**: `129·G·u ≤ v′`. -/
theorem scale_of_units (G u v : PTm n) (h : Γ ⊢[PRAAx] le (num 129 * G * u) v) :
    Γ ⊢[PRAAx] le ((G + G) * ((num 64 * u) * (two * v) + u * v)) (v * (two * v)) := by
  ipra_le (𝔞 v + 𝔞 v) * sl h

/-- **The three conditions at a centre of the stage path**: the stage `t` has the gap `e/F` from
`ρ`, the stage `t + 1` fails it, `|im (r0 − ρ)| ≤ h/s ≤ e/F` and `2·G·(e/F + u/(2v′)) ≤ 1`. -/
theorem join_stage_conditions (g : Grid) (r0 : PTm 1) (t x ρ e F h s G : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hs : Γ ⊢[PRAAx] le one s)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (gap : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 (joinCentre g r0) t x) ρ)) e F)
    (next : Γ ⊢[PRAAx] neg (gapAbove (fstT (qsub (inst2 (joinCentre g r0) (succ t) x) ρ)) e F))
    (near : Γ ⊢[PRAAx] sizeWithin (sndT (qsub (inst1 r0 x) ρ)) h s)
    (hhe : Γ ⊢[PRAAx] le (h * F) (e * s))
    (hG : Γ ⊢[PRAAx] le
      ((G + G) * (e * (two * scalarAt g.shiftDenominator x) + scalarAt g.shiftNumerator x * F))
      (F * (two * scalarAt g.shiftDenominator x))) :
    Γ ⊢[PRAAx] realPositive (qsub (inst2 (joinCentre g r0) t x) ρ) ⋏
      (inCone (qsub (inst2 (joinCentre g r0) t x) ρ) ⋏
        realWithin (qsub (inst2 (joinCentre g r0) t x) ρ) G) :=
  centre_conditions (inst2 (joinCentre g r0) t x) (inst2 (joinCentre g r0) (succ t) x) (inst1 r0 x)
    ρ e F h s (scalarAt g.shiftNumerator x * scalarAt g.kernelDenominator x) (familyDenominator g x)
    G he hF hs (family_denominator_positive g x hw hv) gap (join_gap_upper g r0 t x ρ hw hv) next
    (join_centre_height g r0 t x hw hv) near hhe (join_scale_budget g x e F G hG)

/-- **The three conditions at the last stage** (`LastCentreStage.lastStage`): the stage `0` has the
gap and the search stops before `N`. -/
theorem last_stage_conditions (g : Grid) (r0 : PTm 1) (N x ρ e F h s G : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hs : Γ ⊢[PRAAx] le one s)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (start : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 (joinCentre g r0) zero x) ρ)) e F)
    (passed : Γ ⊢[PRAAx] lt (lastStage (joinCentre g r0) N x ρ e F) N)
    (near : Γ ⊢[PRAAx] sizeWithin (sndT (qsub (inst1 r0 x) ρ)) h s)
    (hhe : Γ ⊢[PRAAx] le (h * F) (e * s))
    (hG : Γ ⊢[PRAAx] le
      ((G + G) * (e * (two * scalarAt g.shiftDenominator x) + scalarAt g.shiftNumerator x * F))
      (F * (two * scalarAt g.shiftDenominator x))) :
    Γ ⊢[PRAAx]
      realPositive (qsub (inst2 (joinCentre g r0) (lastStage (joinCentre g r0) N x ρ e F) x) ρ) ⋏
      (inCone (qsub (inst2 (joinCentre g r0) (lastStage (joinCentre g r0) N x ρ e F) x) ρ) ⋏
        realWithin (qsub (inst2 (joinCentre g r0) (lastStage (joinCentre g r0) N x ρ e F) x) ρ) G) :=
  join_stage_conditions g r0 (lastStage (joinCentre g r0) N x ρ e F) x ρ e F h s G he hF hs hw hv
    (last_stage_gap (joinCentre g r0) N x ρ e F start)
    (last_stage_next (joinCentre g r0) N x ρ e F passed) near hhe hG

/-! ## The other roots -/

/-- **Every root in the box is to the left of a point to the right of the rightmost root of the
box.** -/
theorem centre_left_in_box (R K y H S c i : PTm n)
    (left : Γ ⊢[PRAAx] rationalLE (fstT (entry R (boxRightmost R K y H S))) (fstT c))
    (hi : Γ ⊢[PRAAx] le i K) (hbox : Γ ⊢[PRAAx] inBox y (entry R i) H S) :
    Γ ⊢[PRAAx] sign (fstT (qsub c (entry R i))) :=
  difference_sign _ _ (RationalArgmin.transitive (box_rightmost_point R K y H S i hi hbox) left)

/-- **The roots to the right of the point are outside the box, at distance `≥ D/E`.** `c` is at
the height of `y` and to the right of the rightmost root of the box; `D/E ≤ H/S`. -/
theorem centre_right_separated (R K y H S c D E : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hE : Γ ⊢[PRAAx] le one E) (hDH : Γ ⊢[PRAAx] le (D * S) (E * H))
    (hN : Γ ⊢[PRAAx] le (length R) (succ K))
    (height : Γ ⊢[PRAAx] rationalEq (sndT c) (sndT y))
    (left : Γ ⊢[PRAAx] rationalLE (fstT (entry R (boxRightmost R K y H S))) (fstT c)) :
    Γ ⊢[PRAAx] rightSeparated R (length R) c (boxRightmost R K y H S) D E := by
  ipra_enter [hi, hne, hneg] with [hS, hE, hDH, hN, height, left]
  have hK : _ ⊢[PRAAx] le (var 0) (Syn.shift K) := Order.le_of_lt_succ (lt_of_lt_of_le hi hN)
  exact .orE (in_box_or_not (Syn.shift y) (entry (Syn.shift R) (var 0)) (Syn.shift H) (Syn.shift S))
    (.botE _ (.impE hneg.wk (difference_sign _ _
      (RationalArgmin.transitive (box_rightmost_point _ _ _ _ _ (var 0) hK.wk Prf.hyp0) left.wk))))
    (apart_of_outside _ _ _ _ _ _ _ hE.wk hS.wk hDH.wk height.wk Prf.hyp0)

/-- The rightmost root of the box is to the left of a centre with `re (c − R_k) > 0`. -/
theorem left_of_positive (c r : PTm n) (hpos : Γ ⊢[PRAAx] realPositive (qsub c r)) :
    Γ ⊢[PRAAx] rationalLE (fstT r) (fstT c) :=
  order_of_difference_sign c r (sign_of_positive _ hpos)

/-- **Every untwisted root in the box is to the left of the centre of the stage.** -/
theorem join_left_in_box (g : Grid) (r0 : PTm 1) (Ru Ku t x H S i : PTm n)
    (hpos : Γ ⊢[PRAAx] realPositive (qsub (inst2 (joinCentre g r0) t x)
      (entry Ru (boxRightmost Ru Ku (inst1 r0 x) H S))))
    (hi : Γ ⊢[PRAAx] le i Ku) (hbox : Γ ⊢[PRAAx] inBox (inst1 r0 x) (entry Ru i) H S) :
    Γ ⊢[PRAAx] sign (fstT (qsub (inst2 (joinCentre g r0) t x) (entry Ru i))) :=
  centre_left_in_box Ru Ku (inst1 r0 x) H S _ i (left_of_positive _ _ hpos) hi hbox

/-- **The untwisted roots to the right of the centre of the stage are outside the box, at
distance `≥ D/E`.** -/
theorem join_right_separated (g : Grid) (r0 : PTm 1) (Ru Ku t x H S D E : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hDH : Γ ⊢[PRAAx] le (D * S) (E * H)) (hN : Γ ⊢[PRAAx] le (length Ru) (succ Ku))
    (hpos : Γ ⊢[PRAAx] realPositive (qsub (inst2 (joinCentre g r0) t x)
      (entry Ru (boxRightmost Ru Ku (inst1 r0 x) H S)))) :
    Γ ⊢[PRAAx] rightSeparated Ru (length Ru) (inst2 (joinCentre g r0) t x)
      (boxRightmost Ru Ku (inst1 r0 x) H S) D E :=
  centre_right_separated Ru Ku (inst1 r0 x) H S _ D E hS hE hDH hN
    (join_centre_height g r0 t x hw hv) (left_of_positive _ _ hpos)

#print axioms centre_conditions
#print axioms join_stage_conditions
#print axioms last_stage_conditions
#print axioms scale_of_units
#print axioms join_left_in_box
#print axioms join_right_separated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreGeometry
