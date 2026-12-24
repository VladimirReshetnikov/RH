import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceScalePrecision

/-! # Padding the precision to cover the full product height -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.PlaceScale

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem padding (K X Y : PTm n) {H B : PTm n}
    (k : Γ ⊢[PRAAx] le one K) (b : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le H (precision K X Y H (K * (two * two * B))) := by
  ipra_le [precision] 4 * 𝔞 (seedCap K X Y * K * B) +
    𝔞 H * (8 * sl (Common.one_le_mul _ _ k b) + 7)

theorem widen {K X H Z : PTm n} (k : Γ ⊢[PRAAx] le one K) (x : Γ ⊢[PRAAx] le one X)
    (h : Γ ⊢[PRAAx] le H Z) : Γ ⊢[PRAAx] le H (K * (X * Z)) := by
  ipra_le sl h + 𝔞 Z * sl (Common.one_le_mul _ _ k x)

#print axioms padding
#print axioms widen

end LeanProofs.IPRA.Analysis.PlaceScale
