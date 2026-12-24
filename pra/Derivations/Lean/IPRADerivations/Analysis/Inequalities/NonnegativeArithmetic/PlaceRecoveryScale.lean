import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceScale

/-! # Budget for recovery from a fixed matrix factor -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.PlaceScale

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {d C J Z F c R Q : PTm n}

/-- The threshold is fixed before the denominator Q is chosen. -/
def recoveryCost (d C J Z F : PTm n) := d*d*C*(J*F+Z)

theorem recovery_fit (floor : Γ ⊢[PRAAx] le (recoveryCost d C J Z F) c)
    (hr : Γ ⊢[PRAAx] le one R) (eq : Γ ⊢[PRAAx] Q ≐ c*R) :
    Γ ⊢[PRAAx] le (d * (d * (C * (J*Q))) * (R*F) + d * (d * (C * (Q*Z)))) (Q*Q) := by
  refine le_congr (.eqRefl _) (congrMul (.eqRefl Q) eq.eqSymm) ?_
  ipra_le [recoveryCost] 𝔞 Q * (𝔞 R * sl floor + 𝔞 (d*d*C*Z) * sl hr)

#print axioms recovery_fit

end LeanProofs.IPRA.Analysis.PlaceScale
