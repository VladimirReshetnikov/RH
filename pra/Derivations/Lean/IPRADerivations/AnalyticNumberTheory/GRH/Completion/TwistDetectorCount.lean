import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceSelection

/-!
# Counting marks from finite detector scores

The rational estimate and the reference score share a positive denominator
`R`. The detector marks at `1/2`, and an overestimate of at most `1/8`
means a marked candidate contributes at least `3/8` in the reference score.
Summing this inequality gives the marked-count input of the twist schedule.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistDetectorCount

open_ipra
open TwistChoiceSelection (candidateBody candidateBit markedBody markedCount
  candidate_body_at marked_body_at)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

/-- Mark when the estimate is at least half of the common scale. -/
def detector (estimate : PTm 2) (scale : PTm 1) : PTm 2 :=
  eqb (monus (inst1 scale (var 1)) (two*estimate)) zero

private theorem detector_at (estimate : PTm 2) (scale : PTm 1) (d x : PTm n) :
    inst2 (detector estimate scale) d x =
      eqb (monus (inst1 scale x) (two*inst2 estimate d x)) zero := by
  simp only [detector, inst2, subst_eqb, PTm.subst_monus, subst_inst1, PTm.subst_mul,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Sum the reference scores over the same bounded candidate set as the selector. -/
def candidateScore (score : PTm 2) (D x : PTm n) : PTm n :=
  ap2 (sumF (candidateBody*score)) (succ D) x

private theorem charge (estimate score : PTm 2) (scale : PTm 1) (d x : PTm n)
    (error : Γ ⊢[PRAAx] le (num 8*inst2 estimate d x) (num 8*inst2 score d x+inst1 scale x)) :
    Γ ⊢[PRAAx] le
      ((num 3*inst1 scale x)*inst2 (markedBody (detector estimate scale)) d x)
      (num 8*inst2 (candidateBody*score) d x) := by
  let R := inst1 scale x
  let e := inst2 estimate d x
  let s := inst2 score d x
  let mark := eqb (monus R (two*e)) zero
  have score_at : inst2 (candidateBody*score) d x = candidateBit d x*inst2 score d x := by
    change Syn.subst ![d,x] (candidateBody*score) = _
    rw [PTm.subst_mul]
    exact congrArg (· * inst2 score d x) (candidate_body_at d x)
  rw [marked_body_at, detector_at, score_at]
  change Γ ⊢[PRAAx] le
    ((num 3*R)*(candidateBit d x*monus one (eqb mark zero)))
    (num 8*(candidateBit d x*s))
  refine .orE (Common.eqb_zero_or_one (monus R (two*e)) zero) ?_ ?_
  · have unmarked : (mark ≐ zero) :: Γ ⊢[PRAAx] monus one (eqb mark zero) ≐ zero :=
      Common.eqb_compl_zero_of_eq Prf.hyp0
    have vanished := congrMul (.eqRefl (num 3*R)) (congrMul (.eqRefl (candidateBit d x)) unmarked)
    exact le_congr (vanished.eqTrans (by ipra_ring)).eqSymm (.eqRefl _) (zero_le _)
  · have threshold : (mark ≐ one) :: Γ ⊢[PRAAx] le R (two*e) := Common.eq_of_eqb Prf.hyp0
    have paid : (mark ≐ one) :: Γ ⊢[PRAAx] le (num 3*R) (num 8*s) := by
      ipra_le 4 * sl threshold + sl error.wk
    have bitLe := Common.monus_le_self (Γ := (mark ≐ one) :: Γ) one (eqb mark zero)
    have gate := mul_le_mul_left ((num 3*R)*candidateBit d x) bitLe
    have gated : (mark ≐ one) :: Γ ⊢[PRAAx] le
        ((num 3*R)*(candidateBit d x*monus one (eqb mark zero))) ((num 3*R)*candidateBit d x) :=
      le_congr (by ipra_ring) (by ipra_ring) gate
    exact le_trans gated
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (candidateBit d x) paid))

/-- A normalized first-moment comparison for the detector used by the twist selector. -/
theorem marked_score (estimate score : PTm 2) (scale : PTm 1) (D x : PTm n)
    (accuracy : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ D)) ⟶
      le (num 8*inst2 estimate (var 0) (Syn.shift x))
        (num 8*inst2 score (var 0) (Syn.shift x)+Syn.shift (inst1 scale x)))) :
    Γ ⊢[PRAAx] le
      ((num 3*inst1 scale x)*markedCount (detector estimate scale) D x)
      (num 8*candidateScore score D x) := by
  refine le_congr (.eqRefl _) (by dsimp only [candidateScore]; ipra_ring)
    (sum_scaled_le_weighted_pair (markedBody (detector estimate scale)) (candidateBody*score)
      score (num 3*inst1 scale x) (num 8) zero x x x (succ D) ?_)
  refine .allI (.impI ?_)
  have error : lt (var 0) (Syn.shift (succ D)) :: Γ.map Fm.shift ⊢[PRAAx]
      le (num 8*inst2 estimate (var 0) (Syn.shift x))
        (num 8*inst2 score (var 0) (Syn.shift x)+inst1 scale (Syn.shift x)) := by
    simpa only [Syn.shift, subst_inst1] using accuracy.allOpen.wk.impE Prf.hyp0
  have row := charge estimate score scale (var 0) (Syn.shift x) error
  simpa only [Syn.shift, PTm.subst_mul, PTm.subst_num, subst_inst1, PTm.subst_succ, PTm.subst_zero]
    using le_trans row (le_add_right _ (zero*inst2 score (var 0) (Syn.shift x)))

/-- The finite score bound produces the exact marked-count hypothesis
`W·Z ≤ 3·q·C·D` of `TwistChoiceCount.count_gap`. -/
theorem marked_bound (estimate score : PTm 2) (scale : PTm 1) (q C W D x : PTm n)
    (hR : Γ ⊢[PRAAx] le one (inst1 scale x))
    (accuracy : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ D)) ⟶
      le (num 8*inst2 estimate (var 0) (Syn.shift x))
        (num 8*inst2 score (var 0) (Syn.shift x)+Syn.shift (inst1 scale x))))
    (moment : Γ ⊢[PRAAx] le (W*candidateScore score D x) (q*C*D*inst1 scale x)) :
    Γ ⊢[PRAAx] le (W*markedCount (detector estimate scale) D x) (num 3*q*C*D) := by
  have threshold := marked_score estimate score scale D x accuracy
  apply Common.mul_cancel_le
    (show Γ ⊢[PRAAx] le one (num 3*inst1 scale x) by ipra_pos with [hR])
  ipra_le 𝔞 W * sl threshold + 8 * sl moment + 𝔞 q * 𝔞 C * 𝔞 D * 𝔞 (inst1 scale x)

/-- An unmarked candidate has reference score at most `5/8` of the scale
when the estimate misses the score by at most `1/8` in the other direction. -/
theorem unmarked_score (estimate score : PTm 2) (scale : PTm 1) (d x : PTm n)
    (unmarked : Γ ⊢[PRAAx] inst2 (detector estimate scale) d x ≐ zero)
    (error : Γ ⊢[PRAAx] le (num 8*inst2 score d x) (num 8*inst2 estimate d x+inst1 scale x)) :
    Γ ⊢[PRAAx] le (num 8*inst2 score d x) (num 5*inst1 scale x) := by
  rw [detector_at] at unmarked
  have small : Γ ⊢[PRAAx] le (two*inst2 estimate d x) (inst1 scale x) :=
    .orE (lt_or_le _ _) (le_of_lt Prf.hyp0)
      (.botE _ (succ_ne_zero ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans unmarked.wk)))
  ipra_le 4 * sl small + sl error

#print axioms marked_score
#print axioms marked_bound
#print axioms unmarked_score

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistDetectorCount
