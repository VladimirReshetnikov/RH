import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-!
# Order and power-of-two bounds for `GaussianRootSchedule.binaryLength`

Collects the three elementary consequences of `binary_length_correct` and
`binary_length_minimal`:

* `binary_length_le_of_le_pow`: `x ≤ 2^b → binaryLength x ≤ b`;
* `binary_length_mono`: `x ≤ y → binaryLength x ≤ binaryLength y`;
* `unit_mul_bound`: `x ≤ 2^a → y ≤ 2^b → x * y ≤ 2^(a + b)`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder

open_ipra
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Any dyadic upper bound `x ≤ 2^b` bounds `binaryLength x ≤ b`. -/
theorem binary_length_le_of_le_pow (x b : PTm n) (h : Γ ⊢[PRAAx] le x (pw two b)) :
    Γ ⊢[PRAAx] le (binaryLength x) b :=
  (lt_or_le b (binaryLength x)).orE
    (.botE _ (.impE (binary_length_minimal x b Prf.hyp0) h.wk)) Prf.hyp0

/-- `binaryLength` is monotone. -/
theorem binary_length_mono {x y : PTm n} (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (binaryLength x) (binaryLength y) :=
  binary_length_le_of_le_pow x (binaryLength y) (le_trans h (binary_length_correct y).andE₁)

/-- Product of two dyadic upper bounds: `x ≤ 2^a` and `y ≤ 2^b` give `x * y ≤ 2^(a + b)`. -/
theorem unit_mul_bound {x y a b : PTm n}
    (hx : Γ ⊢[PRAAx] le x (pw two a)) (hy : Γ ⊢[PRAAx] le y (pw two b)) :
    Γ ⊢[PRAAx] le (x*y) (pw two (a+b)) :=
  le_congr (.eqRefl _) (pw_add two a b).eqSymm (Common.mul_le_mul hx hy)

end LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder
