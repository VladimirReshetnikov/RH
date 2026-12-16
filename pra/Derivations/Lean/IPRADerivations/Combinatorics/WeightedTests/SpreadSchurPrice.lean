import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurProduct

/-! # The local price when the scaled minor dominates

Use the two separate row indices. The extra power of N is exactly
the denominator of the count scale. No cancellation of a minor,
a coordinate count or an index is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M b j k f h d v A B U V I J m R D : PTm n}

variable {X : PTm n}

theorem minor_price (N P : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] le one j)
    (level : Γ ⊢[PRAAx] le (pw b (num 17)) M)
    (dim : Γ ⊢[PRAAx] le d (pw b (two*(k*f))))
    (low : Γ ⊢[PRAAx] le v (pw b (num 4*(k*f))))
    (coefficient : Γ ⊢[PRAAx] le (U*V*(R*m)) (pw b (num 3*(k*f))*D))
    (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (direct : Γ ⊢[PRAAx] massBound M b j k f X d U I A)
    (inverse : Γ ⊢[PRAAx] massBound M b j k f X d V J B) :
    Γ ⊢[PRAAx] le (pw (pw M (two*j*f)*(pw N f*X)) k*(v*P*(A*B*(R*m))))
      (pw b (k*f)*(pw N (k*f)*(P*d)*pw (I*J) k)*D) := by
  have pos := pw_one_le (le_trans (pw_one_le hb _) level) (two*j*(k*f))
  apply Common.mul_cancel_le pos
  have pair := mass_product even direct inverse
  have scale := level_gain hb hj level dim low coefficient
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_right (pw N (k*f)*(v*P*(R*m))) pair)) ?_
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_right (pw N (k*f)*(P*d)*pw (I*J) k) scale)

#print axioms minor_price

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
