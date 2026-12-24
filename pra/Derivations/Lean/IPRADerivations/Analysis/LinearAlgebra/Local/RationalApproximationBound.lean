import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Tactic

/-! # The scalar estimate for simultaneous approximation

The error in the rounded column costs K J m. The other term
costs at most P A b m, so taking J = P A b allows cancellation.
A sufficiently large radix then excludes the lower bound m ≤ g z. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalColumnApproximation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K Q m z u l P a A v b g : PTm n}

theorem cancel_error (hj : Γ ⊢[PRAAx] le one (P*A*b))
    (hl : Γ ⊢[PRAAx] le l P) (ha : Γ ⊢[PRAAx] le a A)
    (hu : Γ ⊢[PRAAx] le u (K*(P*A*b)*m)) (hv : Γ ⊢[PRAAx] le v (b*m))
    (bound : Γ ⊢[PRAAx] le (P*A*b*Q*z) (u+l*a*v)) :
    Γ ⊢[PRAAx] le (Q*z) ((K+one)*m) := by
  have h := le_trans bound (Common.add_le_add hu (Common.mul_le_mul (Common.mul_le_mul hl ha) hv))
  exact Common.mul_cancel_le hj (le_congr (by ipra_ring) (by ipra_ring) h)

theorem below_separation (hm : Γ ⊢[PRAAx] le one m)
    (hq : Γ ⊢[PRAAx] lt ((K+one)*g) Q) (h : Γ ⊢[PRAAx] le (Q*z) ((K+one)*m)) :
    Γ ⊢[PRAAx] neg (le m (g*z)) := by
  refine .impI (le_lt_absurd _ (Common.mul_cancel_le hm.wk ?_) hq.wk)
  exact le_trans (le_congr (mul_comm _ _) (by ipra_ring) (mul_le_mul_left Q Prf.hyp0))
    (le_congr (.eqRefl (g*(Q*z))) (by ipra_ring) (mul_le_mul_left g h.wk))

#print axioms cancel_error
#print axioms below_separation

end LeanProofs.IPRA.Analysis.RationalColumnApproximation
