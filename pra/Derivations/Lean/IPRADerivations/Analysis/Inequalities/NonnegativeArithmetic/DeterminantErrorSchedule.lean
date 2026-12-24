import IPRADerivations.Core.Header
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.SubstCommand

/-! # A dyadic scale for a squared error bound

The mass bound is linear in the exponent V. Absorbing its squared
coefficient into V reduces the required estimate to V³ ≤ 2^V. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.DeterminantErrorSchedule

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A K C m V : PTm n}

private theorem advance {j : PTm n}
    (h : Γ ⊢[PRAAx] le ((num 10+j)*(num 10+j)*(num 10+j)) (pw two (num 10+j))) :
    Γ ⊢[PRAAx] le ((num 10+succ j)*(num 10+succ j)*(num 10+succ j)) (pw two (num 10+succ j)) := by
  ipra_rw [add_succ,pw_succ]
  ipra_le 2 * sl h + 𝔞 j * (𝔞 j * (𝔞 j + 27) + 237) + 669

private theorem shifted_cube (j : PTm n) :
    Γ ⊢[PRAAx] le ((num 10+j)*(num 10+j)*(num 10+j)) (pw two (num 10+j)) := by
  ipra_induct j using [pw]
  · ipra_rw [add_zero]
    exact le_congr (.eqRefl _) (pw_numeral 2 10).eqSymm (by ipra_le 24)
  · ipra_step [ih] using [pw]
    exact advance ih

theorem cube_le (hV : Γ ⊢[PRAAx] le (num 10) V) :
    Γ ⊢[PRAAx] le (V*V*V) (pw two V) := by
  ipra_rw [eq_add_of_le hV]
  exact shifted_cube _

def exponent (A K C m : PTm n) := num 10 + num 32*A*K*(C*C)*(m*m)
def mass (C m V : PTm n) := num 4*C*m*V

ipra_subst exponent
ipra_subst mass

/-- A larger exponent also works when it is used in the mass bound. -/
theorem budget (hV : Γ ⊢[PRAAx] le (num 10) V)
    (room : Γ ⊢[PRAAx] le (num 32*A*K*(C*C)*(m*m)) V) :
    let U := mass C m V
    Γ ⊢[PRAAx] le (two*A*K*U*U) (pw two V) := by
  intro U
  ipra_le [U,mass] sl (cube_le hV) + 𝔞 (V*V) * sl room

theorem paid (A K C m : PTm n) :
    let V := exponent A K C m
    let U := mass C m V
    Γ ⊢[PRAAx] le (two*A*K*U*U) (pw two V) :=
  budget (A := A) (K := K) (C := C) (m := m)
    (le_add_right (num 10) _) (le_add_left _ (num 10))

#print axioms cube_le
#print axioms budget
#print axioms paid

end LeanProofs.IPRA.Analysis.DeterminantErrorSchedule
