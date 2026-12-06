import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! Improve a square congruence by one conductor factor. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSquareStep

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (eq_add_quo_of_rem_eq rem_eq_of_eq)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem power_positive (M j : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] pw M j ≐ succ (pred (pw M j)) :=
  Common.pos_of_one_le (pw_one_le hM j)

/-- Two multiples of the conductor with the same residue at one
power of that conductor have squares congruent at the next power. -/
theorem square_at_next_power (M j x y : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hx : Γ ⊢[PRAAx] dvd M x) (hy : Γ ⊢[PRAAx] dvd M y)
    (same : Γ ⊢[PRAAx] rem x (pw M j) ≐ rem y (pw M j)) :
    Γ ⊢[PRAAx] rem (x*x) (pw M (succ j)) ≐ rem (y*y) (pw M (succ j)) := by
  let R := pw M j
  let S := pw M (succ j)
  let qx := quo x R
  let qy := quo y R
  let w := quo x M+quo y M
  have mPos := Common.pos_of_one_le hM
  have rPos := power_positive M j hM
  have remainders : Γ ⊢[PRAAx] x+R*qy ≐ y+R*qx := eq_add_quo_of_rem_eq rPos same
  have sum : Γ ⊢[PRAAx] x+y ≐ M*w := by
    dsimp only [w]
    ipra_lc natEq (eq_of_dvd' mPos hx) + natEq (eq_of_dvd' mPos hy)
  have scale : Γ ⊢[PRAAx] S ≐ R*M := pw_succ M j
  refine rem_eq_of_eq (power_positive M (succ j) hM) (k₁ := qy*w) (k₂ := qx*w) ?_
  ipra_lc (𝔞 x+𝔞 y)*natEq remainders - 𝔞 R*(𝔞 qy-𝔞 qx)*natEq sum +
    𝔞 w*(𝔞 qy-𝔞 qx)*natEq scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSquareStep
