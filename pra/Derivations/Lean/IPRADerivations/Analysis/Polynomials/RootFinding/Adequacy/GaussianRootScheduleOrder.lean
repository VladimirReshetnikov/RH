import IPRADerivations.Foundations.DyadicGain
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-!
# Order and power-of-two bounds for `GaussianRootSchedule.binaryLength`

The minimal dyadic exponent is monotone in its argument. The lemmas
`binary_power` and `unit_mul_bound` give dyadic bounds for powers and
products by multiplying or adding the exponents.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder

open_ipra
open LeanProofs.IPRA.Foundations.DyadicGain (clog clog_le_of_le_pw clog_spec)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Any dyadic upper bound `x ≤ 2^b` bounds `binaryLength x ≤ b`. -/
theorem binary_length_le_of_le_pow (x b : PTm n) (h : Γ ⊢[PRAAx] le x (pw two b)) :
    Γ ⊢[PRAAx] le (binaryLength x) b :=
  (lt_or_le b (binaryLength x)).orE
    (.botE _ (.impE (binary_length_minimal x b Prf.hyp0) h.wk)) Prf.hyp0

/-- The least-zero search and the search for a true comparison bit agree,
including at zero. -/
theorem binary_length_eq_clog (x : PTm n) : Γ ⊢[PRAAx] binaryLength x ≐ clog x :=
  le_antisymm (binary_length_le_of_le_pow _ _ (clog_spec x).andE₁)
    (clog_le_of_le_pw (binary_length_correct x).andE₁)

/-- `binaryLength` is monotone. -/
theorem binary_length_mono {x y : PTm n} (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (binaryLength x) (binaryLength y) :=
  binary_length_le_of_le_pow x (binaryLength y) (le_trans h (binary_length_correct y).andE₁)

/-- Raising a number to the power `j` multiplies its dyadic exponent bound by `j`. -/
theorem binary_power (a j : PTm n) :
    Γ ⊢[PRAAx] le (pw a j) (pw two (binaryLength a*j)) :=
  le_congr (.eqRefl _) (pw_pow two (binaryLength a) j) (pw_le_pw j (binary_length_correct a).andE₁)

/-- Product of two dyadic upper bounds: `x ≤ 2^a` and `y ≤ 2^b` give `x * y ≤ 2^(a + b)`. -/
theorem unit_mul_bound {x y a b : PTm n}
    (hx : Γ ⊢[PRAAx] le x (pw two a)) (hy : Γ ⊢[PRAAx] le y (pw two b)) :
    Γ ⊢[PRAAx] le (x*y) (pw two (a+b)) :=
  le_congr (.eqRefl _) (pw_add two a b).eqSymm (Common.mul_le_mul hx hy)

end LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder
