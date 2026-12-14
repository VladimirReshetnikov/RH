import IPRADerivations.Algebra.FiniteSeries.Frobenius

/-! # The modulus annihilates every jet, even with unreduced coefficients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_scale_modulus (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N q A ≐ jetZero q F N :=
  jet_scale_dvd _ _ _ _ _ hq (dvd_self' (Common.pos_of_one_le hq))

#print axioms jet_scale_modulus

end LeanProofs.IPRA.Algebra.FiniteSeries
