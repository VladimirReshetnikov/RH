import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.CloseExtrema

/-! # Removing a rounding error smaller than a single count

The scale Qc is bracketed by P and R. If the distance between
these scales times U+A is below Q, comparing integer counts at
the two endpoints costs only the original errors cA+B. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations.CloseExtrema (close)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q c P R U V A B G : PTm n}

theorem cancel_remainder {u v r : PTm n} (small : Γ ⊢[PRAAx] lt r Q)
    (bound : Γ ⊢[PRAAx] le (Q*u) (Q*v+r)) : Γ ⊢[PRAAx] le u v := by
  apply Order.le_of_lt_succ
  apply Order.lt_of_mul_lt_mul_left (c := Q)
  exact lt_of_le_of_lt bound (le_congr (add_succ _ _) (mul_succ _ _).eqSymm
    (add_le_add_left _ small))

theorem squeeze (lo : Γ ⊢[PRAAx] le P (Q*c)) (hi : Γ ⊢[PRAAx] le (Q*c) R)
    (width : Γ ⊢[PRAAx] le R (P+G)) (fine : Γ ⊢[PRAAx] lt (G*(U+A)) Q)
    (lower : Γ ⊢[PRAAx] le (P*U) (Q*(V+B) + P*A))
    (upper : Γ ⊢[PRAAx] le (Q*V) (R*(U+A) + Q*B)) :
    Γ ⊢[PRAAx] close (c*A+B) V (c*U) := by
  refine .andI (cancel_remainder fine ?_) (cancel_remainder fine ?_)
  · ipra_le sl upper + 𝔞 (U+A) * sl width + 𝔞 (U+A) * sl lo
  · have slack := mul_le_mul_left G (le_add_right (Γ := Γ) U A)
    ipra_le sl lower + 𝔞 U * sl hi + 𝔞 U * sl width + 𝔞 A * sl lo + sl slack

#print axioms cancel_remainder
#print axioms squeeze

end LeanProofs.IPRA.Analysis.LatticeCount
