import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlacePrefixError
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlacePrefixAway
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlacePrefixSame

/-! # Combining the two cases of a weighted product estimate -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.PlacePrefix

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {c k m r Q D X A u v E a Y Z : PTm n}

/-- Multiply the error inequality by X^(k+1) before cancelling Q.
The exceptional cell need only be identified when the small bound
on the incoming factor fails. -/
theorem step (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one X) (ha : Γ ⊢[PRAAx] le one A)
    (hk : Γ ⊢[PRAAx] lt k r)
    (precision : Γ ⊢[PRAAx] le (pw X r * D * c * pw A r) Q)
    (cell : Γ ⊢[PRAAx] le u A) (height : Γ ⊢[PRAAx] le v (c * pw A k))
    (prod : Γ ⊢[PRAAx] le (Q * Z) (two * E * Y + Q * D * u * v))
    (prior : Γ ⊢[PRAAx] le (pw X k * Y) (budget c Q X m a k))
    (whereAt : (Γ ⊢[PRAAx] k ≐ m) ∧ (Γ ⊢[PRAAx] E ≐ a) ∨
      (Γ ⊢[PRAAx] le (X * E) (c * Q))) :
    Γ ⊢[PRAAx] le (pw X (succ k) * Z) (budget c Q X m a (succ k)) := by
  have err := PlacePrefixError.error hx ha hk precision cell height
  have h : Γ ⊢[PRAAx] le (Q * (pw X (succ k) * Z))
      (two * (X*E) * (pw X k * Y) + Q*Q) := by
    refine le_trans ?_ (add_le_add_left _ err)
    ipra_rw [pw_succ]
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (pw X k * X) prod)
  rcases whereAt with ⟨index,value⟩ | off
  · exact same hc hq h prior index value
  · exact away hc hq h prior off

#print axioms step

end LeanProofs.IPRA.Analysis.PlacePrefix
