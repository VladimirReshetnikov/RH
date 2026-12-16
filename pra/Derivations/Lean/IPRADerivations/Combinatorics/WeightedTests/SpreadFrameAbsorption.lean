import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.Division

/-! # Absorb the loss in the frame bound

Write the local estimate with its square root cleared. The exponent
m/2 from the local bound and the exponent at most m/3 from changing
moments leave room for a factor four in the squared norm. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {b m A v L T U V : PTm n}

private theorem remainder (hb : Γ ⊢[PRAAx] le (num 16) b) (hm : Γ ⊢[PRAAx] le (num 3) m) :
    Γ ⊢[PRAAx] le (num 16*pw b m*pw (pw b (quo m (num 3))) two) (pw (pw b m) two) := by
  have q := Division.mul_quo_le (x := m) (Γ := Γ) (d := num 3) (c := two) (.eqRefl _)
  have e : Γ ⊢[PRAAx] le (one+m+quo m (num 3)*two) (m*two) := by
    apply Common.mul_cancel_le (by ipra_le! : Γ ⊢[PRAAx] le one (num 3))
    ipra_le sl hm+2*sl q
  refine le_trans (mul_le_mul_right _ (mul_le_mul_right _ hb)) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (pw_le_pw_exp (le_trans (by ipra_le!) hb) e)

theorem absorb (hb : Γ ⊢[PRAAx] le (num 16) b) (hm : Γ ⊢[PRAAx] le (num 3) m)
    (hv : Γ ⊢[PRAAx] le one v)
    (frame : Γ ⊢[PRAAx] le (pw (U*v) two) (pw b m*pw (V*A) two))
    (price : Γ ⊢[PRAAx] le (L*A) (pw b (quo m (num 3))*(v*T))) :
    Γ ⊢[PRAAx] le (num 4*(L*U)) (pw b m*(T*V)) := by
  apply Common.mul_cancel_le hv
  apply PowerTactics.pt_le_of_pw_le_pw Common.one_le_two
  have four : Γ ⊢[PRAAx] pw (num 4) two ≐ num 16 := by
    ipra_rw [Common.pw_two]
    ipra_ring
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_right (pw (num 4) two*pw L two) frame)) ?_
  ipra_rw [four]
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_left (num 16*pw b m*pw V two) (pw_le_pw two price))) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_right (pw (v*T*V) two) (remainder hb hm))

/-- A single cleared local estimate gives room for an additive
error both at the frame moment and at the main moment. -/
theorem both (hb : Γ ⊢[PRAAx] le (num 16) b) (hm : Γ ⊢[PRAAx] le (num 3) m)
    (hv : Γ ⊢[PRAAx] le one v)
    (frame : Γ ⊢[PRAAx] le (pw (U*v) two) (pw b m*pw (V*A) two))
    (price : Γ ⊢[PRAAx] le (L*A) (pw b (quo m (num 3))*(v*T))) :
    Γ ⊢[PRAAx] le (num 4*(v*U)) (pw b m*(A*V)) ⋏
      le (num 4*(L*U)) (pw b m*(T*V)) := by
  refine .andI (absorb hb hm hv frame ?_) (absorb hb hm hv frame price)
  exact le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right (v*A) (pw_one_le (le_trans (by ipra_le!) hb) _))

#print axioms absorb
#print axioms both

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
