import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenTail
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenScale
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameAbsorption

/-! # Pay for an open-cell pairing at either moment

The actual discriminant occurs with exponent extra t + k - 1.
Use only k powers. The original lattice index can only help. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P M j k f b t x v V U W X I : PTm n}

def levelPower (M j f k : PTm n) := pw M (two*j*f*k)
def discPower (x t k : PTm n) := pw x (extra t+pred k)

ipra_subst levelPower
ipra_subst discPower [subst_extra]

theorem open_price (hk : Γ ⊢[PRAAx] le one k)
    (ht : Γ ⊢[PRAAx] le one t) (hx : Γ ⊢[PRAAx] le one x)
    (hi : Γ ⊢[PRAAx] le one I)
    (paid : Γ ⊢[PRAAx] le (num 4*(v*(U*P*levelPower M j f k)))
      (pw b (k*f)*(X*(V*W)))) :
    Γ ⊢[PRAAx] le (num 4*(v*P*pw (pw M (two*j*f)*x) k)*U)
      (pw b (k*f)*(W*X*pw I k)*(V*discPower x t k)) := by
  have big : Γ ⊢[PRAAx] le one (extra t) := Common.one_le_mul _ _ (by ipra_le!) (pw_one_le ht _)
  have inc : Γ ⊢[PRAAx] le k (extra t+pred k) := by
    have eq := Common.pos_of_one_le hk
    ipra_le! with [big,eq]
  have h := Common.mul_le_mul (pw_one_le hi k) (pw_le_pw_exp hx inc)
  unfold levelPower at paid
  unfold discPower
  exact le_congr (by ipra_pow_eq) (by ipra_ring) (Common.mul_le_mul paid h)

theorem error_price
    (hi : Γ ⊢[PRAAx] le one I)
    (gauge : Γ ⊢[PRAAx] le X (decay b k f))
    (paid : Γ ⊢[PRAAx] le (num 4*(v*P)) (pw b (k*f)*(U*(W*decay b k f)))) :
    Γ ⊢[PRAAx] le (num 4*(v*P*X)*one) (pw b (k*f)*(W*U*pw I k)*pw (decay b k f) two) := by
  refine tail_price gauge ?_
  exact le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul paid (pw_one_le hi k))

#print axioms open_price
#print axioms error_price

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
