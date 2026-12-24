import IPRADerivations.Foundations.PowerTactics

/-! # Comparing a sum of weighted powers to a single power -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.WeightedPowerSum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For `F ≤ A`, replace all but one factor of `F` by `A`.
The remaining comparison is independent of the degree. -/
theorem absorb (u v p j e d A F : PTm n)
    (small : Γ ⊢[PRAAx] le u (p*v)) (base : Γ ⊢[PRAAx] le F A)
    (room : Γ ⊢[PRAAx] le (e*(p+j)*F) A) :
    Γ ⊢[PRAAx] le (e*(u*pw F (succ d)+j*(v*(pw A d*F)))) (v*pw A (succ d)) := by
  have bound := pw_le_pw d base
  ipra_rw [pw_succ F d, pw_succ A d]
  ipra_le 𝔞 (e*pw F d*F)*sl small + 𝔞 (e*p*v*F)*sl bound + 𝔞 (v*pw A d)*sl room

#print axioms absorb

end LeanProofs.IPRA.Analysis.WeightedPowerSum
