import IPRADerivations.Algebra.DividedPowers.OrdinaryPower

/-! # Correcting a parallelogram identity by powers of a common jet

When the exponents obey the additive parallelogram law, their powers
contribute the same product to both sides. The correction preserves
the factor D without requiring any of the jets to be invertible. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem jet_weight_pair (W : Jet c) (a b r s : PTm n)
    (h : Γ ⊢[PRAAx] a + b ≐ r + r + s + s) :
    jetPow c W a * jetPow c W b = jetPow c W r ^ 2 * jetPow c W s ^ 2 := by
  rw [← jetPow_add, jetPow_congr c W h, jetPow_add, jetPow_add, jetPow_add]
  ring

theorem jet_pair_correct {A B R S D : Jet c} (h : A * B = R ^ 2 * S ^ 2 * D)
    (W : Jet c) (a b r s : PTm n) (hpar : Γ ⊢[PRAAx] a + b ≐ r + r + s + s) :
    (A * jetPow c W a) * (B * jetPow c W b) =
      (R * jetPow c W r) ^ 2 * (S * jetPow c W s) ^ 2 * D := by
  rw [mul_mul_mul_comm, h, jet_weight_pair c W a b r s hpar]
  ring

theorem jet_pair_special (W : Jet c) (δ : PTm n) :
    jetPow c W δ ^ 2 = jetPow c W (two * δ) := by
  rw [← jetPow_two, jetPow_pow]
  exact jetPow_congr c W (mul_comm δ two)

#print axioms jet_weight_pair
#print axioms jet_pair_correct
#print axioms jet_pair_special

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
