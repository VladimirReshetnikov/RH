import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceSelection
import IPRADerivations.Core.SpecializeTactic

/-! Relate one fixed table failure test to the score detector on each
width, allowing their data to differ while keeping the candidate class. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaExcludedMask

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band_bit)
open TwistChoiceSelection (candidateBit candidate_guards candidate_bit_of_guards markedBody marked_body_at parameters)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem candidate_bit (d x : PTm n) : Γ ⊢[PRAAx] Bit (candidateBit d x) := by
  unfold candidateBit
  exact band_bit (Common.eqb_zero_or_one _ _) (band_bit (Common.eqb_zero_or_one _ _)
    (band_bit (Common.eqb_zero_or_one _ _) (Common.eqb_zero_or_one _ _)))

/-- If an unmarked candidate passes the fixed test, every candidate that
fails the fixed test is marked by this detector. -/
theorem marked_le (test detector : PTm 2) (i q a x y : PTm n)
    (passes : Γ ⊢[PRAAx] (candidateBit i (parameters q a y) ≐ one) ⟶
      (inst2 detector i (parameters q a y) ≐ zero) ⟶ (inst2 test i (parameters q a x) ≐ zero)) :
    Γ ⊢[PRAAx] le (inst2 (markedBody test) i (parameters q a x))
      (inst2 (markedBody detector) i (parameters q a y)) := by
  let X := parameters q a x
  let Y := parameters q a y
  let f := inst2 test i X
  let g := inst2 detector i Y
  rw [marked_body_at, marked_body_at]
  ipra_cases (candidate_bit (Γ := Γ) i X) as [outside, candidate] with [passes]
  · exact Common.le_of_eq_zero (mul_eq_zero_of_left outside)
  · have guards := candidate_guards i q a x candidate
    have there := candidate_bit_of_guards i q a y guards.andE₁ guards.andE₂.andE₁
      guards.andE₂.andE₂.andE₁ guards.andE₂.andE₂.andE₂.andE₂
    ipra_cases (Common.eqb_zero_or_one (Γ := _) g zero) as [marked, unmarked]
      with [candidate, there, passes]
    · have left := (congrMul candidate (.eqRefl (monus one (eqb f zero)))).eqTrans (one_mul _)
      have right := (congrMul there ((congrMonus (.eqRefl one) marked).eqTrans (monus_zero one))).eqTrans (one_mul one)
      exact le_congr left.eqSymm right.eqSymm (Common.monus_le_self one (eqb f zero))
    · have off := (passes.impE there).impE (Common.eq_of_eqb unmarked)
      exact Common.le_of_eq_zero (mul_eq_zero_of_right (Common.eqb_compl_zero_of_eq off))

/-- The same table test must accept when a candidate is unmarked anywhere
in this detector's finite range. -/
def acceptsUpTo (test detector : PTm 2) (D x y : PTm n) : Fm PTm n := .all
  (le (var 0) (Syn.shift D) ⟶
    (candidateBit (var 0) (Syn.shift y) ≐ one) ⟶
    (inst2 detector (var 0) (Syn.shift y) ≐ zero) ⟶
    (inst2 test (var 0) (Syn.shift x) ≐ zero))

ipra_subst acceptsUpTo [Syn.subst_shift, Syn.shift_subst]

/-- The pointwise mark comparison on any annulus contained in the
original detector's inclusive cutoff. -/
theorem annulus_dominated (test detector : PTm 2) (L M D q a x y : PTm n)
    (inside : Γ ⊢[PRAAx] le (L+M) (succ D))
    (passes : Γ ⊢[PRAAx] acceptsUpTo test detector D (parameters q a x) (parameters q a y)) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 (markedBody test) (Syn.shift L+var 0) (Syn.shift (parameters q a x)))
        (inst2 (markedBody detector) (Syn.shift L+var 0) (Syn.shift (parameters q a y)))) := by
  ipra_enter [hi] with [inside, passes] using [subst_pairT, subst_acceptsUpTo]
  let i := Syn.shift L+var 0
  have offset : _ ⊢[PRAAx] lt i (Syn.shift L+Syn.shift M) :=
    le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left (Syn.shift L) hi)
  have h : _ ⊢[PRAAx] le i (Syn.shift D) := Order.le_of_lt_succ (le_trans offset inside)
  ipra_specialize passes at i as accepted with [h] using [acceptsUpTo, subst_pairT,
    Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
  exact marked_le test detector i (Syn.shift q) (Syn.shift a) (Syn.shift x) (Syn.shift y) accepted

#print axioms marked_le
#print axioms annulus_dominated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaExcludedMask
