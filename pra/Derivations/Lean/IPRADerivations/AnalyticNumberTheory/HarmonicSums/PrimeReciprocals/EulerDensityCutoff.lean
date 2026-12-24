import IPRADerivations.Foundations.DyadicGain

/-! # Reserving a fixed part of a dyadic exponent

The first C powers of two pay for a factor C. After applying the
density estimate to the remaining exponent, restore C using X ≤ Y. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations.DyadicGain (le_pow_self)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C L X Y A : PTm n}

theorem density_fit (h : Γ ⊢[PRAAx] le C L) :
    Γ ⊢[PRAAx] le (C * pw two (monus L C)) (pw two L) := by
  have p := (congrAp2 powF (eq_add_of_le h) (.eqRefl two)).eqTrans (pw_add _ _ _)
  exact le_congr (.eqRefl _) p.eqSymm (mul_le_mul_right _ (le_pow_self C))

theorem density_absorb (h : Γ ⊢[PRAAx] le C L) (den : Γ ⊢[PRAAx] le X Y)
    (main : Γ ⊢[PRAAx] le ((two + monus L C) * X) (A * Y)) :
    Γ ⊢[PRAAx] le (L * X) ((C + A) * Y) := by
  have tail := le_trans (mul_le_mul_right X (le_add_left (monus L C) two)) main
  have split := (congrMul (eq_add_of_le h) (.eqRefl X)).eqTrans (add_mul _ _ _)
  exact le_congr split.eqSymm (add_mul C A Y).eqSymm (Common.add_le_add (mul_le_mul_left C den) tail)

#print axioms density_fit
#print axioms density_absorb

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
