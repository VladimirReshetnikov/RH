import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.OppositePowerSum

/-! # Support of terms bounded by an opposite residue weight -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.OppositePowerSum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A term under the weighted bound needs a separate vanishing
argument only on the intersection of the two supports. -/
theorem zero_on_support {q N y X A B : PTm n}
    (bound : Γ ⊢[PRAAx] le X (A*oppositeWeight q N y*B))
    (hit : Γ ⊢[PRAAx] lt y N ⟶ dvd q (y+one) ⟶ X ≐ zero) :
    Γ ⊢[PRAAx] X ≐ zero := by
  ipra_rcases lt_or_le y N as near | far with [bound,hit]
  · ipra_rcases eq_or_ne (rem (y+one) q) zero as valid | miss with [near,bound,hit]
    · exact (hit.impE near).impE valid
    · have off := weight_zero q N y (.impI miss.wk)
      ipra_rw [off,mul_zero,zero_mul] at bound
      exact le_antisymm bound (zero_le _)
  · have off := weight_zero q N y (.impI (le_lt_absurd _ far.wk .hyp0))
    ipra_rw [off,mul_zero,zero_mul] at bound
    exact le_antisymm bound (zero_le _)

#print axioms zero_on_support

end LeanProofs.IPRA.AnalyticNumberTheory.OppositePowerSum
