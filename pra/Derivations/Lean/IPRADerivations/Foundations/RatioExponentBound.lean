import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.CommonLemmas

/-! # Comparing exponents at a single finite cutoff

For a ratio W = a/b ≥ 1, suppose L ≤ A W^n and W^r ≤ B L.
If r > n, cancelling W^n shows W ≤ A B. This puts the cutoff
L below A (A B)^n, a bound independent of r. For equal positive exponents, comparing
the two powers also bounds the ratio of the two bases. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Foundations.RatioExponentBound

open_ipra

variable {k : ℕ} {Γ : List (Fm PTm k)} {a b n r A B L : PTm k}

theorem lower_exponent (hb : Γ ⊢[PRAAx] le one b) (grow : Γ ⊢[PRAAx] le b a)
    (step : Γ ⊢[PRAAx] le n r) (hi : Γ ⊢[PRAAx] le (pw a r) (B * pw b r)) :
    Γ ⊢[PRAAx] le (pw a n) (B * pw b n) := by
  let d := monus r n
  have split (x : PTm k) := (congrAp2 powF (eq_add_of_le step) (.eqRefl x)).eqTrans (pw_add x n d)
  have bound := le_congr (split a) (congrMul (.eqRefl B) (split b)) hi
  apply Common.mul_cancel_le (pw_one_le hb d)
  ipra_le! with [bound,pw_le_pw d grow]

theorem ratio_bound (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le one L)
    (lo : Γ ⊢[PRAAx] le (L * pw b n) (A * pw a n))
    (hi : Γ ⊢[PRAAx] le (pw a (succ n)) (B * L * pw b (succ n))) :
    Γ ⊢[PRAAx] le a (A * B * b) := by
  have bound := le_congr (pw_succ a n) (congrMul (.eqRefl _) (pw_succ b n)) hi
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hl (pw_one_le hb n))
  ipra_le! with [lo,bound]

theorem exponent_le (hb : Γ ⊢[PRAAx] le one b) (grow : Γ ⊢[PRAAx] le b a)
    (cut : Γ ⊢[PRAAx] lt (A * pw (A * B) n) L)
    (lo : Γ ⊢[PRAAx] le (L * pw b n) (A * pw a n))
    (hi : Γ ⊢[PRAAx] le (pw a r) (B * L * pw b r)) :
    Γ ⊢[PRAAx] le r n := by
  refine .orE (lt_or_le n r) ?_ Prf.hyp0
  have hl := le_trans (Common.one_le_succ _) cut
  have ab := ratio_bound hb.wk hl.wk lo.wk (lower_exponent hb.wk grow.wk Prf.hyp0 hi.wk)
  have prod := le_congr (.eqRefl _) (pw_mul_bases (A*B) b n) (pw_le_pw n ab)
  refine le_lt_absurd _ ?_ cut.wk
  apply Common.mul_cancel_le (pw_one_le hb.wk n)
  exact le_congr (mul_comm L _) (by ipra_ring) (le_trans lo.wk (mul_le_mul_left A prod))

variable {s t : PTm k}

/-- Transfer the lower estimate along s/t ≤ a/b. -/
theorem lower_of_le (ht : Γ ⊢[PRAAx] le one t) (ord : Γ ⊢[PRAAx] le (s*b) (a*t))
    (lo : Γ ⊢[PRAAx] le (L * pw t n) (A * pw s n)) :
    Γ ⊢[PRAAx] le (L * pw b n) (A * pw a n) := by
  have scale := le_congr (pw_mul_bases s b n) (pw_mul_bases a t n) (pw_le_pw n ord)
  apply Common.mul_cancel_le (pw_one_le ht n)
  ipra_le! with [lo,scale]

/-- Equal exponents give (a/b)^n ≤ A B (s/t)^n. -/
theorem power_excess (lo : Γ ⊢[PRAAx] le (L * pw t n) (A * pw s n))
    (hi : Γ ⊢[PRAAx] le (pw a n) (B * L * pw b n)) :
    Γ ⊢[PRAAx] le (pw (a*t) n) (A*B * pw (s*b) n) := by
  refine le_congr (pw_mul_bases a t n).eqSymm (congrMul (.eqRefl _) (pw_mul_bases s b n).eqSymm) ?_
  ipra_le! with [lo,hi]

theorem excess (hn : Γ ⊢[PRAAx] le one n)
    (lo : Γ ⊢[PRAAx] le (L * pw t n) (A * pw s n))
    (hi : Γ ⊢[PRAAx] le (pw a n) (B * L * pw b n)) :
    Γ ⊢[PRAAx] le (a*t) (A*B * (s*b)) := by
  have bound := le_trans (power_excess lo hi) (mul_le_mul_right _ (le_base_pw hn))
  have h := le_congr (.eqRefl _) (pw_mul_bases (A*B) (s*b) n).eqSymm bound
  have e := Common.pos_of_one_le hn
  exact Common.pw_le_cancel (le_congr (congrAp2 powF e (.eqRefl _)) (congrAp2 powF e (.eqRefl _)) h)

/-- A strict exponent gap forces a gap of any prescribed factor K
between the ratios, with a cutoff that only uses the smaller exponent. -/
theorem gap {K : PTm k} (hb : Γ ⊢[PRAAx] le one b) (ht : Γ ⊢[PRAAx] le one t)
    (grow : Γ ⊢[PRAAx] le t s) (strict : Γ ⊢[PRAAx] lt n r)
    (cut : Γ ⊢[PRAAx] lt (A * pw K n * pw (A * pw K n * B) n) L)
    (lo : Γ ⊢[PRAAx] le (L * pw b n) (A * pw a n))
    (hi : Γ ⊢[PRAAx] le (pw s r) (B * L * pw t r)) :
    Γ ⊢[PRAAx] lt (K*s*b) (a*t) := by
  refine .orE (lt_or_le (K*s*b) (a*t)) Prf.hyp0 ?_
  have h := lower_of_le (a := K*s) (b := t) hb.wk Prf.hyp0 lo.wk
  have low := le_congr (.eqRefl _)
    ((congrMul (.eqRefl A) (pw_mul_bases K s n)).eqTrans (mul_assoc A _ _).eqSymm) h
  exact le_lt_absurd _ (exponent_le ht.wk grow.wk cut.wk low hi.wk) strict.wk

#print axioms lower_exponent
#print axioms ratio_bound
#print axioms exponent_le
#print axioms lower_of_le
#print axioms power_excess
#print axioms excess
#print axioms gap

end LeanProofs.IPRA.Foundations.RatioExponentBound
