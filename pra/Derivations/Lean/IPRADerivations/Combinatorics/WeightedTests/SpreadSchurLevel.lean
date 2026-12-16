import IPRADerivations.Foundations.PowerTactics

/-! # Absorb the two kernel losses into the level

With j positive, M at least b^17 and h = k f, the two powers
b^(13 j h) leave eight powers of b^h. Six pay for the dimension
and the low moment denominator. The remaining two can absorb a
loss when clearing the scalar coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M b j k f h d v A B U V I J m R D : PTm n}

theorem level_gain
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] le one j)
    (level : Γ ⊢[PRAAx] le (pw b (num 17)) M)
    (dim : Γ ⊢[PRAAx] le d (pw b (two*h)))
    (low : Γ ⊢[PRAAx] le v (pw b (num 4*h)))
    (coefficient : Γ ⊢[PRAAx] le (U*V*(R*m)) (pw b (num 3*h)*D)) :
    Γ ⊢[PRAAx] le (v*d*pw (pw b (num 13)) (two*j*h)*(U*V*(R*m)))
      (pw M (two*j*h)*(pw b h*D)) := by
  have pay : Γ ⊢[PRAAx] le (num 4*h+two*h+num 13*(two*j*h)+num 3*h)
      (num 17*(two*j*h)+h) := by
    ipra_le 8*𝔞 h*sl hj
  have bound := Common.mul_le_mul (Common.mul_le_mul (Common.mul_le_mul low dim)
    (le_refl (pw (pw b (num 13)) (two*j*h)))) coefficient
  refine le_trans bound (le_trans ?_ (mul_le_mul_right _ (pw_le_pw (two*j*h) level)))
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_right D (pw_le_pw_exp hb pay))

#print axioms level_gain

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
