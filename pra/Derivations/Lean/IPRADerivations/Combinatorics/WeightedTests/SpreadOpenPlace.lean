import IPRADerivations.Foundations.PowerTactics

/-! # Local cost of the open cell

The box contributes 9·37 powers of the base per squared dimension,
and the inverse scale contributes 2·60. The remaining scale factor
uses the upper bound once after the adjacent powers cancel. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A G B H d S T K L R t b e k : PTm n}

theorem open_box (lower : Γ ⊢[PRAAx] le T (S*pw b (num 60*pw t two)))
    (radius : Γ ⊢[PRAAx] le R (pw b (num 37*t))) :
    Γ ⊢[PRAAx] le (pw R (num 9*t)*pw T two) (pw S two*pw b (num 453*pw t two)) := by
  ipra_rw [Common.pw_two t] at lower
  ipra_rw [Common.pw_two t]
  exact le_congr (.eqRefl _) (by ipra_pow_eq)
    (Common.mul_le_mul (pw_le_pw (num 9*t) radius) (pw_le_pw two lower))

private theorem open_place_scale (hk : Γ ⊢[PRAAx] le one k)
    (upper : Γ ⊢[PRAAx] le S (T*pw b (num 46*pw t two))) :
    Γ ⊢[PRAAx] le (pw (two*pw T two) (pred k)*pw (pw S k) two)
      (pw (pw T k) two*pw (pw S two) (pred k)*pw two k*pw b (num 92*pw t two)) := by
  have next := Common.pos_of_one_le hk
  have small : Γ ⊢[PRAAx] le (pred k) k := by ipra_le! with [next]
  have pay := Common.mul_le_mul (pw_le_pw_exp Common.one_le_two small) (pw_le_pw two upper)
  exact le_congr (by ipra_pow_eq with [next]) (by ipra_pow_eq with [next])
    (mul_le_mul_left (pw (S*T) (two*pred k)) pay)

theorem open_place
    (hs : Γ ⊢[PRAAx] le one S) (ht : Γ ⊢[PRAAx] le one T) (hk : Γ ⊢[PRAAx] le one k)
    (lower : Γ ⊢[PRAAx] le T (S*pw b (num 60*pw t two)))
    (upper : Γ ⊢[PRAAx] le S (T*pw b (num 46*pw t two)))
    (scale : Γ ⊢[PRAAx] le (L*pw T k) (K*pw S k*pw b (num 92*pw t (num 3))))
    (radius : Γ ⊢[PRAAx] le R (pw b (num 37*t)))
    (cost : Γ ⊢[PRAAx] le (A*G*pw (pw S two) e*pw (pw S two) (pred k))
      (B*H*pw d two*pw (pw R (num 9*t)*pw T two) e*pw (two*pw T two) (pred k))) :
    Γ ⊢[PRAAx] le (A*G*pw L two)
      (B*H*pw d two*pw K two*(pw two k*pw b
        (num 453*pw t two*e+(num 92*pw t two+num 184*pw t (num 3))))) := by
  have prod := Common.mul_le_mul cost (pw_le_pw two scale)
  have pay := Common.mul_le_mul (pw_le_pw e (open_box lower radius)) (open_place_scale hk upper)
  apply Common.mul_cancel_le (pw_one_le hs (two*(e+pred k)))
  apply Common.mul_cancel_le (pw_one_le ht (two*k))
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) prod) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (B*H*pw d two*pw K two*pw b (num 184*pw t (num 3))) pay)

#print axioms open_box
#print axioms open_place

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
