import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.WeightedSelector

/-! # Charging a rational correction before rounding

Clear L once, together with the denominator of the selector.
The budget and its corrected value may both be negative. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zceil zceil_le_zceil_of_mul_le_mul)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- If the rate equals the denominator times half the multiplicity,
a bound at that rate clears without any residual division by the rate. -/
theorem clear_rate {D I μ L V U : PTm k} (pos : Γ ⊢[PRAAx] le one I)
    (rate : Γ ⊢[PRAAx] D*μ ≐ two*I)
    (bound : Γ ⊢[PRAAx] le (I*L*U) (succ I*μ*V)) :
    Γ ⊢[PRAAx] le (L*D*U) (succ I*two*V) := by
  apply Common.mul_cancel_le pos
  ipra_le 𝔞 D * sl bound with -𝔞 (succ I*V)*natEq rate

theorem scaled_charge {D I C K G S U B Z L V W A : PTm k}
    (hL : Γ ⊢[PRAAx] le one L) (hA : Γ ⊢[PRAAx] le one A)
    (bound : Γ ⊢[PRAAx] le (L*D*U) V) :
    Γ ⊢[PRAAx] zle
      (zceil (ZT.ofNat L*netAllowance D I C K G S (W+zero) B Z - ZT.ofNat V) (L*A))
      (zceil (netAllowance D I C K G S (W+U) B Z) A) := by
  apply zceil_le_zceil_of_mul_le_mul (Common.one_le_mul _ _ hL hA) hA
  unfold netAllowance
  ipra_zle 𝔞 A * sl bound

#print axioms clear_rate
#print axioms scaled_charge

end LeanProofs.IPRA.Analysis.GradedExponential
