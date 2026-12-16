import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeParameters

/-! # The cost of a cutoff error in the open cell

Use the cubic gauge estimate before raising to the moment exponent.
One copy of the cubic decay in k covers the entire discriminant and
level factor. The second can pay for the normalization of the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open Gauges (parameters gauge_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M N b t f j k X P v Y : PTm n}

def decay (b k f : PTm n) := pw b (pw k (num 3)*f)
ipra_subst decay

theorem open_gauge (par : Γ ⊢[PRAAx] parameters b M N t f)
    (hk : Γ ⊢[PRAAx] le (pw t (num 3)) k)
    (hj : Γ ⊢[PRAAx] le j t)
    (hx : Γ ⊢[PRAAx] le X (pw b (num 270*pw t two*f))) :
    Γ ⊢[PRAAx] le (pw (pw M (two*j*f)*X) k) (decay b k f) := by
  unfold parameters at par
  ipra_rcases par as ⟨hb,ht,_,_,hm,_⟩
  have pos := le_trans Common.one_le_two hb
  have h := le_trans hx (le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right _ (pw_one_le pos (num 60*t*f))))
  have g := gauge_bound (T := one) pos ht hj hm
    (pw_le_pw two (mul_le_mul_left (pw M (two*j*f)) (le_congr (.eqRefl _)
      (Common.mul_one_right _).eqSymm h)))
  have base := le_congr (.eqRefl _) (Common.mul_one_right _) (Common.le_of_sq_le
    (le_congr (Common.pw_two _) (Common.pw_two _) g))
  have kp := le_trans (pw_one_le (by ipra_le! with [ht]) _) hk
  refine le_trans (pw_le_pw k base) ?_
  unfold decay
  refine le_congr (pw_pow _ _ _).eqSymm (.eqRefl _) (pw_le_pw_exp pos ?_)
  have cube : Γ ⊢[PRAAx] pw k (num 3) ≐ k*k*k := by ipra_pow_eq
  ipra_rw [cube]
  ipra_le 𝔞 f*𝔞 k*sl hk + 𝔞 f*𝔞 k*𝔞 k*sl kp

theorem tail_price
    (gauge : Γ ⊢[PRAAx] le X (decay b k f))
    (normal : Γ ⊢[PRAAx] le (num 4*(v*P)) (Y*decay b k f)) :
    Γ ⊢[PRAAx] le (num 4*(v*P*X)*one) (Y*pw (decay b k f) two) :=
  le_congr (by ipra_ring) (by ipra_pow_eq) (Common.mul_le_mul normal gauge)

#print axioms open_gauge
#print axioms tail_price

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
