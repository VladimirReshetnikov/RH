import IPRADerivations.Foundations.PowerTactics

/-! # Compare two directional integrals with the coefficient scale

The input numerator can be an upper bound for the magnitude of a
signed sum. Opposite directions may have different normalization
factors, including extra factors on either side of the square comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D R P C a d q M X Y s t u v L K : PTm n}

theorem balance
    (hq : Γ ⊢[PRAAx] le one q)
    (num : Γ ⊢[PRAAx] le (q*a) (d*M))
    (hp : Γ ⊢[PRAAx] le one P)
    (cs : Γ ⊢[PRAAx] le (P*pw M two) (X*Y*C))
    (direct : Γ ⊢[PRAAx] le (s*X) (u*L))
    (inverse : Γ ⊢[PRAAx] le (t*Y) (v*K))
    (scale : Γ ⊢[PRAAx] le (D*C*(L*K)) (R*P*pw q two)) :
    Γ ⊢[PRAAx] le (s*t*D*pw a two) (u*v*R*pw d two) := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hp (pw_one_le hq two))
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_left (s*t*D*P) (pw_le_pw two num))) ?_
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_left (s*t*D*pw d two) cs)) ?_
  refine le_trans (le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_left (D*C*pw d two) (Common.mul_le_mul direct inverse))) ?_
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (u*v*pw d two) scale)

#print axioms balance

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
