import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.TotientCorollaries

/-!
# `gcd · lcm = ab`

Packet: `diophantine-number-theory/number_theory_ipra_2026-11-22`, `chapters/elementary.tex`, `el:valuation`:
"The valuations of `gcd(a, b)` and `lcm(a, b)` are the respective minima and maxima. In particular
`gcd(a, b) lcm(a, b) = ab`."

The product identity follows from `TotientCorollaries.product_div_gcd_all` for all inputs.
Here **`gcd_mul_lcm`** specializes it to the positive inputs of the statement. The valuations are `LcmUpto.val_lcm` (the maximum) and
`ValuationAdd.val_gcd_le`, `val_gcd_ge` (the minimum).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GcdLcm

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **`gcd(a, b) · lcm(a, b) = ab`** for `a, b ≥ 1`. -/
theorem gcd_mul_lcm {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] gcd a b * lcm a b ≐ a * b :=
  let _ := ha
  let _ := hb
  (TotientCorollaries.product_div_gcd_all a b).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GcdLcm
