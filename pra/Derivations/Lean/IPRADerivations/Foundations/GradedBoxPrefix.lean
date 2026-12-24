import IPRADerivations.Foundations.GradedBox

/-! # Grade thresholds and coordinate bounds

The first v grades are exactly the positions below limit J W v.
A position in the box already witnesses positivity of both radices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GradedBox

open_ipra
open FiniteSetExponential (fst_lt snd_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J W v z z' : PTm n}

private theorem right_pos {a b : PTm n} (h : Γ ⊢[PRAAx] lt z (a*b)) :
    Γ ⊢[PRAAx] b ≐ succ (pred b) := by
  refine .orE (zero_or_succ b) ?_ Prf.hyp0
  exact le_lt_absurd _ (le_congr (mul_eq_zero_of_right (a := a) Prf.hyp0).eqSymm
    (.eqRefl z) (zero_le z)) h.wk

theorem stride_pos (hz : Γ ⊢[PRAAx] lt z (limit J W v)) :
    Γ ⊢[PRAAx] le one (J*W) :=
  Common.one_le_of_pos (right_pos hz)

theorem grade_mono (hb : Γ ⊢[PRAAx] le one (J*W)) (h : Γ ⊢[PRAAx] le z z') :
    Γ ⊢[PRAAx] le (grade J W z) (grade J W z') :=
  Common.succ_le_succ (Division.quo_mono (Common.pos_of_one_le hb) h)

theorem grade_le_iff (z v : PTm n) (hb : Γ ⊢[PRAAx] le one (J*W)) :
    Γ ⊢[PRAAx] Fm.iff (le (grade J W z) v) (lt z (limit J W v)) := by
  have pos := Common.pos_of_one_le hb
  exact .iffI (.impI (lt_congr (.eqRefl z) (mul_comm (J*W) v)
    (Division.lt_mul_of_quo_lt pos.wk Prf.hyp0))) (.impI (fst_lt pos.wk Prf.hyp0))

theorem bounds (hz : Γ ⊢[PRAAx] lt z (limit J W v)) :
    Γ ⊢[PRAAx] le one (grade J W z) ⋏ le (grade J W z) v ⋏
      lt (addr J W z) J ⋏ lt (word J W z) W := by
  have hb := Common.pos_of_one_le (stride_pos hz)
  have low := snd_lt hb z
  have hw := right_pos low
  exact .andI (Common.one_le_succ _) (.andI (fst_lt hb hz)
    (.andI (fst_lt hw low) (snd_lt hw _)))

#print axioms stride_pos
#print axioms grade_mono
#print axioms grade_le_iff
#print axioms bounds

end LeanProofs.IPRA.Foundations.GradedBox
