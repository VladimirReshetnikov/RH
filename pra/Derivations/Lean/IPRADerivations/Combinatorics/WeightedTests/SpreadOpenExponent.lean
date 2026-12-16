import IPRADerivations.Foundations.PowerTactics

/-! # Absorbing the open-cell frame loss

The frame-box estimate and the two scale factors cost at most an eighth
of the exponent. The binary factor fits in another eighth. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {t b k : PTm n}

def extra (t : PTm n) := num 100000*pw t (num 4)

def lossAt (t : PTm n) :=
  num 453*pw t two*extra t+(num 92*pw t two+num 184*pw t (num 3))

ipra_subst extra
ipra_subst lossAt [subst_extra]

theorem open_exponent (ht : Γ ⊢[PRAAx] le (num 376) t)
    (hk : Γ ⊢[PRAAx] le (num 32000*pw t (num 9)) k) :
    Γ ⊢[PRAAx] le (num 8*lossAt t) k := by
  have pos : Γ ⊢[PRAAx] le one t := by ipra_le! with [ht]
  have low : Γ ⊢[PRAAx] le (num 24) t := by ipra_le! with [ht]
  have sq := pw_le_pw_exp pos (show Γ ⊢[PRAAx] le two (num 6) by ipra_le!)
  have cube := pw_le_pw_exp pos (show Γ ⊢[PRAAx] le (num 3) (num 6) by ipra_le!)
  have high : Γ ⊢[PRAAx] le (num 24*num 24*num 24*pw t (num 6)) (pw t (num 9)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq)
      (mul_le_mul_right _ (Common.mul_le_mul (Common.mul_le_mul low low) low))
  have main : Γ ⊢[PRAAx] num 453*pw t two*extra t ≐ num 453*num 100000*pw t (num 6) := by
    unfold extra
    ipra_pow_eq
  unfold lossAt
  ipra_rw [main]
  ipra_le! with [sq,cube,high,hk]

theorem open_loss (f : PTm n) (ht : Γ ⊢[PRAAx] le (num 376) t)
    (hk : Γ ⊢[PRAAx] le (num 32000*pw t (num 9)) k)
    (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b) :
    Γ ⊢[PRAAx] le (pw (pw two (k*f)*pw b (lossAt t*f)) (num 4)) (pw b (k*f)) := by
  have base := le_trans (pw_le_pw_exp Common.one_le_two
    (show Γ ⊢[PRAAx] le (num 8) (num 32) by ipra_le!)) hb
  have frame := pw_le_pw_exp (le_trans (pw_one_le Common.one_le_two _) hb)
    (mul_le_mul_right f (open_exponent ht hk))
  apply Common.le_of_sq_le
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (Common.mul_le_mul (pw_le_pw (k*f) base) frame)

#print axioms open_exponent
#print axioms open_loss

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
