import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialDisk
import IPRADerivations.Analysis.Polynomials.Translation.ChartOverlap
import IPRADerivations.Analysis.Polynomials.Translation.ChartDictionaryAffine
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleFamily

/-!
# The stage charts of the stage family

`ActualScheduleFamily.stageGrid g₀` keeps every program of a base grid `g₀` at the datum `x` and
gives the stage `t` the kernel exponent

  `σ_t = a_t / b`,   `a_t = j₀·2v₀ ∸ t·u₀w₀`,   `b = w₀·2v₀`

(`kernel_numerator_at`, `kernel_denominator_at`), with the shift `u₀/v₀` of the Taylor argument.
Its window at the stage `t` is read in the chart `s = σ_t - (u₀/v₀)·z`. Here the evaluator tables
are carried into these charts by `ChartDictionaryAffine.stageTable`:

  `familyTable g₀ P N t x c_J (z) = P(σ_t - c_J - (u₀/v₀)·z)`              (`family_evaluation`).

Proved here, as object derivations for free `t`, `x`:

* `family_step`: while the exponent of the stage `t+1` is not truncated
  (`(t+1)·u₀w₀ ≤ j₀·2v₀`, the hypothesis of `ActualScheduleFamily.kernel_step`), the centre of the
  stage `t` moved by `-(u₀/v₀)·(1/2)` is the centre of the stage `t+1`;
* `family_overlap`: tables `P'`, `P` that agree within `2^-e` on a disk `|w| ≤ R/S` about the
  centre of the stage `t+1`, with `(u₀/v₀)(10/16) ≤ R/S`, give the change of centre
  `FinitePolePilotTransfer.chartOverlap` between their tables in the charts of the stages `t+1`
  and `t` (for one table the agreement is exact, `family_overlap_self`);
* `family_disk_cap`: a cap on `|w| ≤ R/S` about the stage centre gives the cap on
  `|z| ≤ (R·v₀)/(S·u₀)` of the stage table.

Not proved here: the positivity `1 ≤ w₀`, `1 ≤ v₀`, `1 ≤ u₀`, the non-truncation `room`, the caps
and the agreements are hypotheses (named arguments of each theorem).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartDictionaryStages

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qadd qmul)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleFamily (stageGrid kernel_step kernel_denominator_at)
open GaussianPolynomialDisk (diskCap)
open ChartOverlap (chartOverlap)
open ChartDictionaryAffine (stageCentre stageScale stageTable centreCap centreAgreement stage_step
  stage_overlap stage_disk_cap stage_evaluation centre_agreement_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator `a_t = j₀·2v₀ ∸ t·u₀w₀` of the kernel exponent of the stage `t`. -/
def familyNumerator (g₀ : Grid) (t x : PTm n) : PTm n := scalarAt (stageGrid g₀).kernelNumerator (pairT t x)

/-- The common denominator `b = w₀·2v₀`. -/
def familyDenominator (g₀ : Grid) (x : PTm n) : PTm n :=
  scalarAt g₀.kernelDenominator x*(two*scalarAt g₀.shiftDenominator x)

/-- The evaluator table `P` in the chart of the stage `t`: `z ↦ P(σ_t - c_J - (u₀/v₀)·z)`. -/
def familyTable (g₀ : Grid) (P N t x cJ : PTm n) : PTm n :=
  stageTable P N (familyNumerator g₀ t x) (familyDenominator g₀ x) cJ (scalarAt g₀.shiftNumerator x)
    (scalarAt g₀.shiftDenominator x)

/-- The denominator of the stage family is the kernel denominator of every stage. -/
theorem family_denominator_at (g₀ : Grid) (t x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (stageGrid g₀).kernelDenominator (pairT t x) ≐ familyDenominator g₀ x := kernel_denominator_at g₀ t x

/-- `familyTable g₀ P N t x c_J (z) = P(σ_t - c_J - (u₀/v₀)·z)`. -/
theorem family_evaluation (g₀ : Grid) (P N t x cJ z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N) :
    Γ ⊢[PRAAx] evaluate (familyTable g₀ P N t x cJ) z ≐
      evaluate P (qadd (stageCentre (familyNumerator g₀ t x) (familyDenominator g₀ x) cJ)
        (qmul (stageScale (scalarAt g₀.shiftNumerator x) (scalarAt g₀.shiftDenominator x)) z)) :=
  stage_evaluation P N _ _ cJ _ _ z hP

/-- **One stage step of the family.** -/
theorem family_step (g₀ : Grid) (t x cJ : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g₀.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x))
    (room : Γ ⊢[PRAAx] le (succ t*(scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x))
      (scalarAt g₀.kernelNumerator x*(two*scalarAt g₀.shiftDenominator x))) :
    Γ ⊢[PRAAx] qadd (stageCentre (familyNumerator g₀ t x) (familyDenominator g₀ x) cJ)
        (qmul (stageScale (scalarAt g₀.shiftNumerator x) (scalarAt g₀.shiftDenominator x)) ChartOverlap.half) ≐
      stageCentre (familyNumerator g₀ (succ t) x) (familyDenominator g₀ x) cJ :=
  stage_step _ _ _ _ _ cJ hw hv (kernel_step g₀ t x room)

/-- **The overlap of the stage family.** -/
theorem family_overlap (g₀ : Grid) (P' N' P N t x cJ R S e : PTm n)
    (hP' : Γ ⊢[PRAAx] length P' ≐ succ N') (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g₀.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x)) (hS : Γ ⊢[PRAAx] le one S)
    (room : Γ ⊢[PRAAx] le (succ t*(scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x))
      (scalarAt g₀.kernelNumerator x*(two*scalarAt g₀.shiftDenominator x)))
    (reach : Γ ⊢[PRAAx] le (scalarAt g₀.shiftNumerator x*num 10*S) (R*(scalarAt g₀.shiftDenominator x*num 16)))
    (agree : Γ ⊢[PRAAx] centreAgreement P' P
      (stageCentre (familyNumerator g₀ (succ t) x) (familyDenominator g₀ x) cJ) R S e) :
    Γ ⊢[PRAAx] chartOverlap (familyTable g₀ P' N' (succ t) x cJ) (familyTable g₀ P N t x cJ) e :=
  stage_overlap P' N' P N _ _ _ _ _ cJ R S e hP' hP hw hv hS (kernel_step g₀ t x room) reach agree

/-- One table in the charts of two consecutive stages overlaps exactly. -/
theorem family_overlap_self (g₀ : Grid) (P N t x cJ R S e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g₀.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x)) (hS : Γ ⊢[PRAAx] le one S)
    (room : Γ ⊢[PRAAx] le (succ t*(scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x))
      (scalarAt g₀.kernelNumerator x*(two*scalarAt g₀.shiftDenominator x)))
    (reach : Γ ⊢[PRAAx] le (scalarAt g₀.shiftNumerator x*num 10*S) (R*(scalarAt g₀.shiftDenominator x*num 16))) :
    Γ ⊢[PRAAx] chartOverlap (familyTable g₀ P N (succ t) x cJ) (familyTable g₀ P N t x cJ) e :=
  family_overlap g₀ P N P N t x cJ R S e hP hP hw hv hS room reach (centre_agreement_self _ _ _ _ _)

/-- The cap transport into the chart of the stage `t`. -/
theorem family_disk_cap (g₀ : Grid) (P N t x cJ R S A D : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x)) (hS : Γ ⊢[PRAAx] le one S)
    (cap : Γ ⊢[PRAAx] centreCap P (stageCentre (familyNumerator g₀ t x) (familyDenominator g₀ x) cJ) R S A D) :
    Γ ⊢[PRAAx] diskCap (familyTable g₀ P N t x cJ) (R*scalarAt g₀.shiftDenominator x)
      (S*scalarAt g₀.shiftNumerator x) A D :=
  stage_disk_cap P N _ _ cJ _ _ R S A D hP hu hv hS cap

#print axioms family_step
#print axioms family_overlap
#print axioms family_disk_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartDictionaryStages
