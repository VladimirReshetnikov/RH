import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageOneOverlapClassSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinBridgeTail
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-!
# The common head schedule: precision, cutoff and column precision

`StageOneOverlapClassSum` fixes, from a requested precision `r` and the denominator `b`, the
cutoff `X = headCutoff r b` and the phase precision `p = headPrecision r b` of every Euler head.
`MellinBridgeClassSum.mellin_against_class_sum` uses them with three side conditions: the tail
needs `X ≥ 2^{2b·t}` and `E^W ≥ 2^{2b·t}` (`hXt`, `hTt`), and the class sum needs a column
precision `s'` with `columnPrecision q s' ≤ p` (`hcol`). This module reads them off the
definitions:

* `le_binary_length`: `2^t ≤ M` gives `t ≤ binaryLength M`; `pays`: `e·2^k ≤ 2^{bl(e)+k}`.
* `head_precision_later`: `r ≤ p`.
* `head_precision_pays`: `2^r·(X·bl X) ≤ 2^p`. The precision contains the bit length of
  `4·2^r·lowerDen b·coefficientCost X`, and `coefficientCost X ≥ X·bl X`.
* `head_cutoff_large`: for `t ≤ r` (and `b ≥ 1`), `2^{t·2b} ≤ X`. The cutoff contains the
  hyperbola threshold at accuracy `8·lowerDen b·2^r`, whose low scale has bit length at least `r`.
* `power_cutoff_large`: for `b ≤ W` and `2^{2t} ≤ E`, `2^{t·2b} ≤ E^W`.
* `column_fits`, `column_unit`: for `c = columnPrecision q 0 ≤ p` and `s' = p − c`,
  `columnPrecision q s' ≤ p` and `2^c·2^{s'} = 2^p`.

Not proved here: nothing is open; each statement is derived from its listed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinCostSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianDyadicRowTail (cutoff)
open RawCharacterFractionalLogWeight (stride)
open RetainedCharacterColumnCancellation (columnPrecision)
open StageOneOverlapClassSum (headCutoff headPrecision nameClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Binary lengths -/

/-- `2^t ≤ M` gives `t ≤ binaryLength M`. -/
theorem le_binary_length (t M : PTm n) (h : Γ ⊢[PRAAx] le (unit t) M) :
    Γ ⊢[PRAAx] le t (binaryLength M) := by
  let m := binaryLength M
  refine .orE (lt_or_le m t) ?_ Prf.hyp0
  let Δ := lt m t :: Γ
  have hm : Δ ⊢[PRAAx] le one (unit m) := unit_positive m
  have grow : Δ ⊢[PRAAx] lt (unit m) (unit (succ m)) :=
    le_congr (by ipra_ring) ((by ipra_ring : Δ ⊢[PRAAx] unit m+unit m ≐ unit m*two).eqTrans (pw_succ two m).eqSymm)
      (add_le_add₂ (le_refl (unit m)) hm)
  have up : Δ ⊢[PRAAx] le (unit (succ m)) (unit m) :=
    le_trans (unit_monotone (Prf.hyp0 : Δ ⊢[PRAAx] lt m t)) (le_trans h.wk (binary_length_correct M).andE₁)
  exact le_lt_absurd _ up grow

/-- `e·2^k ≤ 2^{bl(e)+k}`. -/
theorem pays (e k : PTm n) : Γ ⊢[PRAAx] le (e*unit k) (unit (binaryLength e+k)) :=
  le_congr (.eqRefl _) (pw_add two _ _).eqSymm (mul_le_mul_right (unit k) (binary_length_correct e).andE₁)

/-! ### The head precision -/

/-- The head precision is at least the requested precision. -/
theorem head_precision_later (r b : PTm n) : Γ ⊢[PRAAx] le r (headPrecision r b) := by
  let s := nameClock r b
  have h1 : Γ ⊢[PRAAx] le r (StageOneOverlapLogDerivative.progressionPrecision r b) :=
    le_trans (le_add_right r (binaryLength (StageOneOverlapLogDerivative.comparisonCost b))) (le_add_right _ (num 4))
  have h2 : Γ ⊢[PRAAx] le (StageOneOverlapLogDerivative.progressionPrecision r b) s :=
    RetainedEulerQuotientSchedule.observation_later _ _ _
  have h3 : Γ ⊢[PRAAx] le s (RawCharacterFractionalLogName.observationClock s zero b) :=
    le_trans (le_succ_self s) (le_add_right _ _)
  have h4 : Γ ⊢[PRAAx] le (RawCharacterFractionalLogName.observationClock s zero b) (headPrecision r b) :=
    le_trans (le_add_right _ (RawCharacterFractionalLogName.observationClock s one b))
      (le_trans (le_add_right _ _) (le_add_left _ (num 7)))
  exact le_trans h1 (le_trans h2 (le_trans h3 h4))

theorem lower_den_positive (b : PTm n) : Γ ⊢[PRAAx] le one (RetainedEulerQuotientSchedule.lowerDen b) :=
  positive_product _ _ Common.one_le_two
    (positive_product _ _ Common.one_le_two (RetainedFractionalNameInverse.denominator_positive b))

/-- **Precision pays the cutoff.** `2^r·(X·bl X) ≤ 2^p` at `X = headCutoff r b`,
`p = headPrecision r b`. -/
theorem head_precision_pays (r b : PTm n) :
    Γ ⊢[PRAAx] le (unit r*(headCutoff r b*binaryLength (headCutoff r b))) (unit (headPrecision r b)) := by
  let X := headCutoff r b
  let M := num 4*unit r*RetainedEulerQuotientSchedule.lowerDen b*RetainedEulerQuotientSchedule.coefficientCost X
  have hsc : Γ ⊢[PRAAx] le one (ChangedLevelPrimeFactor.sampleCost : PTm n) :=
    le_trans (positive_product _ _ (pw_one_le (Common.one_le_succ (num 2)) (num 8)) (Common.one_le_succ (num 315)))
      (le_add_left _ _)
  have i1 : Γ ⊢[PRAAx] le (binaryLength X) (succ X*(binaryLength X*ChangedLevelPrimeFactor.sampleCost)) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (Common.mul_le_mul (Common.one_le_succ X) (Common.mul_le_mul (le_refl (binaryLength X)) hsc))
  have hcc : Γ ⊢[PRAAx] le (X*binaryLength X) (RetainedEulerQuotientSchedule.coefficientCost X) :=
    mul_le_mul_left X (le_trans i1 (le_add_right _ _))
  have hr4 : Γ ⊢[PRAAx] le (unit r) (num 4*unit r*RetainedEulerQuotientSchedule.lowerDen b) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (Common.mul_le_mul (Common.mul_le_mul (Common.one_le_succ (num 3)) (le_refl (unit r))) (lower_den_positive b))
  have hM : Γ ⊢[PRAAx] le (unit r*(X*binaryLength X)) M := Common.mul_le_mul hr4 hcc
  have hbl : Γ ⊢[PRAAx] le M (unit (binaryLength M)) := (binary_length_correct M).andE₁
  have hp : Γ ⊢[PRAAx] le (binaryLength M) (headPrecision r b) :=
    le_trans (le_add_left _ _) (le_add_left _ (num 7))
  exact le_trans hM (le_trans hbl (unit_monotone hp))

/-! ### The cutoffs -/

/-- **Head cutoff.** For `t ≤ r`, `2^{t·2b} ≤ headCutoff r b`. -/
theorem head_cutoff_large (r b t : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ht : Γ ⊢[PRAAx] le t r) :
    Γ ⊢[PRAAx] le (cutoff (stride one b) t) (headCutoff r b) := by
  let rate := stride one b
  let A := rate*num 17
  let E := RetainedEulerQuotientSchedule.accuracy b (unit r)
  let S := GaussianDyadicHyperbolaTail.splitAt rate A A E
  let L := GaussianDyadicHyperbolaTail.lowScaleAt rate A A E
  have hrate : Γ ⊢[PRAAx] le one rate := positive_product _ _ (Common.one_le_succ one) hb
  have hA : Γ ⊢[PRAAx] le one A := positive_product _ _ hrate (Common.one_le_succ (num 16))
  have hS : Γ ⊢[PRAAx] le one S := unit_positive _
  have hE : Γ ⊢[PRAAx] le (unit r) E :=
    le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (unit r) (positive_product _ _ (Common.one_le_succ (num 7)) (lower_den_positive b)))
  have hrest : Γ ⊢[PRAAx] le one (S*(A*(num 4*(A*unit rate)))) :=
    positive_product _ _ hS (positive_product _ _ hA
      (positive_product _ _ (Common.one_le_succ (num 3)) (positive_product _ _ hA (unit_positive _))))
  have hM : Γ ⊢[PRAAx] le (unit r) (E*(S*(A*(num 4*(A*unit rate))))) :=
    le_trans hE (le_congr (Common.mul_one_right E) (.eqRefl _) (mul_le_mul_left E hrest))
  have hL : Γ ⊢[PRAAx] le t L := le_trans ht (le_binary_length r _ hM)
  have hc : Γ ⊢[PRAAx] le (cutoff rate t) (cutoff rate L) := unit_monotone (mul_le_mul_right rate hL)
  have hth : Γ ⊢[PRAAx] le (cutoff rate L) (GaussianDyadicHyperbolaTail.thresholdAt rate A A E) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hS)
  have hX : Γ ⊢[PRAAx] le (GaussianDyadicHyperbolaTail.thresholdAt rate A A E) (headCutoff r b) :=
    le_add_right _ _
  exact le_trans hc (le_trans hth hX)

/-- **Mellin cutoff.** For `b ≤ W` and `2^{2t} ≤ E`, `2^{t·2b} ≤ E^W`. -/
theorem power_cutoff_large (E W b t : PTm n) (hWb : Γ ⊢[PRAAx] le b W)
    (hEt : Γ ⊢[PRAAx] le (unit (two*t)) E) :
    Γ ⊢[PRAAx] le (cutoff (stride one b) t) (pw E W) := by
  have h1 : Γ ⊢[PRAAx] le (pw (unit (two*t)) W) (pw E W) := pw_le_pw W hEt
  have h2 : Γ ⊢[PRAAx] pw (unit (two*t)) W ≐ unit ((two*t)*W) := pw_pow two (two*t) W
  have h3 : Γ ⊢[PRAAx] le (t*stride one b) ((two*t)*W) :=
    le_congr (by unfold stride; ipra_ring) (.eqRefl _) (mul_le_mul_left (two*t) hWb)
  exact le_trans (unit_monotone h3) (le_congr h2 (.eqRefl _) h1)

/-! ### The column precision -/

theorem column_split (q s : PTm n) :
    Γ ⊢[PRAAx] columnPrecision q s ≐ columnPrecision q zero+s := by
  unfold columnPrecision
  ipra_ring

/-- With `s' = p − columnPrecision q 0`, the column precision fits under `p`. -/
theorem column_fits (q p : PTm n) (h : Γ ⊢[PRAAx] le (columnPrecision q zero) p) :
    Γ ⊢[PRAAx] le (columnPrecision q (monus p (columnPrecision q zero))) p :=
  le_congr ((eq_add_of_le h).eqTrans (column_split q _).eqSymm) (.eqRefl _) (le_refl p)

/-- `2^c·2^{p−c} = 2^p` for `c = columnPrecision q 0 ≤ p`. -/
theorem column_unit (q p : PTm n) (h : Γ ⊢[PRAAx] le (columnPrecision q zero) p) :
    Γ ⊢[PRAAx] unit (columnPrecision q zero)*unit (monus p (columnPrecision q zero)) ≐ unit p :=
  (pw_add two _ _).eqSymm.eqTrans (congrAp2 powF (eq_add_of_le h).eqSymm (.eqRefl two))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinCostSchedule
