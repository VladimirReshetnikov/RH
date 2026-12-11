import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRationalDetectorCount
import IPRADerivations.Core.SpecializeTactic

/-! Convert the rational detector score bound into the exact scheduled
choice. Prime supply and the implication from a small score to the
table test are the remaining analytic inputs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaScheduledChoice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open RationalNonnegativePowers (fraction_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open TwistChoiceCount (widthExponent meanConst primeBound detectorBound)
open TwistChoiceSelection (parameters candidateBit candidateCount candidate_guards markedCount chosen
  first_passing_of_count_gap)
open TwistThetaMarkedFirstMoment (firstMoment)
open TwistThetaRationalDetectorCount (detector count_bound unmarked_threshold)
open TwistThetaDetectorSchedule (timeRoot timeCutoff schedule_gap_of_scores)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def catalogueBudget (q k h : PTm n) : PTm n :=
  q*meanConst k*(timeCutoff q k h*timeCutoff q k h)*timeRoot q k h

ipra_subst catalogueBudget [meanConst]

/-- The exact bounded arithmetic hypothesis for the detector-to-table
implication, at the selector's positive candidate addresses. -/
def smallScorePasses (score test : PTm 2) (D R x : PTm n) : Fm PTm n := .all
  (le (var 0) (Syn.shift D) ⟶
    (candidateBit (var 0) (Syn.shift x) ≐ one) ⟶
    rationalLE (inst2 score (pred (var 0)) (Syn.shift x)) (fraction (Syn.shift R) two) ⟶
    (inst2 test (var 0) (Syn.shift x) ≐ zero))

ipra_subst smallScorePasses [Syn.subst_shift, Syn.shift_subst]

theorem marked_gap (score : PTm 2) (R : PTm 1) (q k h a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k)
    (threshold : Γ ⊢[PRAAx] inst1 R (parameters q a y) ≐ detectorBound q k h)
    (supply : Γ ⊢[PRAAx] le (primeBound q k h)
      (num 4*q*k*(q+widthExponent q k h)*candidateCount (primeBound q k h) (parameters q a y)))
    (budget : Γ ⊢[PRAAx] rationalLE (firstMoment (detector score R) score (primeBound q k h)
      (parameters q a y) (parameters q a y)) (fraction (catalogueBudget q k h) one)) :
    Γ ⊢[PRAAx] lt (markedCount (detector score R) (primeBound q k h) (parameters q a y))
      (candidateCount (primeBound q k h) (parameters q a y)) := by
  let D := primeBound q k h
  let x := parameters q a y
  let Z := markedCount (detector score R) D x
  have positive : Γ ⊢[PRAAx] le one (detectorBound q k h) := by
    ipra_pos with [hq] using [detectorBound, TwistChoiceCount.width]
  have raw := count_bound score R D q a y (catalogueBudget q k h) one (le_refl one)
    (le_congr (.eqRefl _) threshold.eqSymm positive) budget
  have clear : Γ ⊢[PRAAx] le (detectorBound q k h*Z) (two*catalogueBudget q k h) :=
    le_congr ((Common.mul_one_right (inst1 R x*Z)).eqTrans (congrMul threshold (.eqRefl Z))) (.eqRefl _) raw
  exact schedule_gap_of_scores q k h (candidateCount D x) Z hq hk supply
    (le_congr (.eqRefl _) (by unfold catalogueBudget; ipra_ring) clear)

private theorem unmarked_passes (score test : PTm 2) (R : PTm 1) (q k h a y : PTm n)
    (threshold : Γ ⊢[PRAAx] inst1 R (parameters q a y) ≐ detectorBound q k h)
    (small : Γ ⊢[PRAAx] smallScorePasses score test (primeBound q k h) (detectorBound q k h) (parameters q a y)) :
    let D := primeBound q k h
    let x := parameters q a y
    Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift D) ⟶
      (candidateBit (var 0) (Syn.shift x) ≐ one) ⟶
      (inst2 (detector score R) (var 0) (Syn.shift x) ≐ zero) ⟶
      (inst2 test (var 0) (Syn.shift x) ≐ zero)) := by
  intro D x
  ipra_enter [hi, hc, off] with [threshold, small] using [D, x, detectorBound]
  let d : PTm (n+1) := var 0
  let x' := parameters (Syn.shift q) (Syn.shift a) (Syn.shift y)
  have hPrime := (candidate_guards d (Syn.shift q) (Syn.shift a) (Syn.shift y) hc).andE₁
  have index := Common.pos_of_one_le (le_trans Common.one_le_two hPrime.andE₁)
  have observed := (congrInst2 (detector score R) index.eqSymm (.eqRefl x')).eqTrans off
  have value := unmarked_threshold score R (pred d) x' observed
  have smallValue := rationalLE_congr (.eqRefl _)
    (fraction_congr threshold (.eqRefl two)) value
  ipra_specialize small at (var 0) as accepts using
    [smallScorePasses, Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
  exact ((accepts.impE hi).impE hc).impE smallValue

/-- If the residue class supplies enough primes and a sufficiently
small literal score passes the table test, the computed search accepts. -/
theorem choose_of_paid_scores (score test : PTm 2) (R : PTm 1) (q k h a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k)
    (threshold : Γ ⊢[PRAAx] inst1 R (parameters q a y) ≐ detectorBound q k h)
    (supply : Γ ⊢[PRAAx] le (primeBound q k h)
      (num 4*q*k*(q+widthExponent q k h)*candidateCount (primeBound q k h) (parameters q a y)))
    (budget : Γ ⊢[PRAAx] rationalLE (firstMoment (detector score R) score (primeBound q k h)
      (parameters q a y) (parameters q a y)) (fraction (catalogueBudget q k h) one))
    (small : Γ ⊢[PRAAx] smallScorePasses score test (primeBound q k h) (detectorBound q k h) (parameters q a y)) :
    let D := primeBound q k h
    let x := parameters q a y
    let d := chosen test D x
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d x ≐ one) ⋏ (inst2 test d x ≐ zero) :=
  first_passing_of_count_gap (detector score R) test _ _
    (marked_gap score R q k h a y hq hk threshold supply budget)
    (unmarked_passes score test R q k h a y threshold small)

#print axioms marked_gap
#print axioms choose_of_paid_scores

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaScheduledChoice
