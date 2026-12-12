import IPRADerivations.Algebra.HermitianForms
import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.Gcd

/-!
# The norm form of the order of an imaginary quadratic field is nonnegative

For the order `ω² − ω + D = 0` with `D = D' + 1 ≥ 1` (that is `a = −D`, `b = 1` in
`Algebra/QuadraticOrder`), the norm of `z = re + im · ω` is `N(z) = re² + re · im + D · im²`.

* `four_norm`: `4 N(z) = (2 re + im)² + (4D' + 3) · im²`;
* `four_norm_nonneg`: `0 ≤ 4 N(z)`, with the natural-number witness
  `|2 re + im|² + (4D' + 3) · |im|²` (`Core/IntOrder.sq_nat`: the square of an integer term is a
  natural number);
* `zle_cancel_four`: `0 ≤ 4u` gives `0 ≤ u` for an integer term `u`;
* `norm_nonneg`: `0 ≤ N(z)`;
* `norm_mul`: `N(z w) = N(z) N(w)` (for every `a`, `b`).

These are the first order statements about the order in this representation: everything in
`Algebra/HermitianForms`, `TraceForm`, `SplitNeighbor` is an identity. The norm form is the Hermitian
form of rank one, so `norm_nonneg` is the rank-one case of "definite"; `4D' + 3 = 4D − 1` is minus the
discriminant of the order, which is where the field being imaginary is used.

Not done: `N(z) = 0` only for `z = 0`, and positivity of forms of higher rank.
-/

namespace LeanProofs.IPRA.Algebra.NormPositive

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The parameter `a = −(D' + 1)` of the order `ω² − ω + (D' + 1) = 0`. -/
abbrev cmA (D' : PTm n) : ZT n := -ZT.ofNat (succ D')

/-- The parameter `b = 1` of the order `ω² − ω + (D' + 1) = 0`. -/
abbrev cmB : ZT n := ZT.natLit 1

/-- `4 N(z) = (2 re + im)² + (4D' + 3) · im²`. -/
theorem four_norm (D' : PTm n) (z : QT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.natLit 4 * norm (cmA D') cmB z)
      (ZT.sq (ZT.natLit 2 * z.re + z.im) +
        ZT.ofNat (succ (num 4 * D' + num 2)) * ZT.sq z.im) := by
  ipra_lc [norm, cmA, cmB]

/-- `0 ≤ 4 N(z)`. -/
theorem four_norm_nonneg (D' : PTm n) (z : QT n) :
    Γ ⊢[PRAAx] zle (ZT.natLit 0) (ZT.natLit 4 * norm (cmA D') cmB z) := by
  refine zle_of_toZ
    (ad (ZT.natLit 2 * z.re + z.im).pos (ZT.natLit 2 * z.re + z.im).neg *
        ad (ZT.natLit 2 * z.re + z.im).pos (ZT.natLit 2 * z.re + z.im).neg +
      succ (num 4 * D' + num 2) * (ad z.im.pos z.im.neg * ad z.im.pos z.im.neg)) ?_
  ipra_lc -ZT.toZ_eq (four_norm (Γ := Γ) D' z) - sq_nat (Γ := Γ) (ZT.natLit 2 * z.re + z.im) -
    (4 * Groth.ι (Q.mk Γ D') + 3) * sq_nat (Γ := Γ) z.im

/-- `0 ≤ 4u` gives `0 ≤ u`. -/
theorem zle_cancel_four {u : ZT n} (h : Γ ⊢[PRAAx] zle (ZT.natLit 0) (ZT.natLit 4 * u)) :
    Γ ⊢[PRAAx] zle (ZT.natLit 0) u := by
  have h0 : Γ ⊢[PRAAx] le (num 0 + (num 4 * u.neg + zero * u.pos))
      ((num 4 * u.pos + zero * u.neg) + zero) := h
  have h1 : Γ ⊢[PRAAx] le (num 4 * (num 0 + u.neg)) (num 4 * (u.pos + zero)) :=
    le_congr (by ipra_ring) (by ipra_ring) h0
  exact mul_le_cancel_at (c := num 3) (by ipra_ring) h1

/-- **The norm form of the order of an imaginary quadratic field is nonnegative.** -/
theorem norm_nonneg (D' : PTm n) (z : QT n) :
    Γ ⊢[PRAAx] zle (ZT.natLit 0) (norm (cmA D') cmB z) :=
  zle_cancel_four (four_norm_nonneg D' z)

/-- The norm is multiplicative. -/
theorem norm_mul (a b : ZT n) (z w : QT n) :
    Γ ⊢[PRAAx] ZT.eq (norm a b (QT.mul a b z w)) (norm a b z * norm a b w) := by
  ipra_lc [norm, QT.mul]

#print axioms four_norm_nonneg
#print axioms norm_nonneg
#print axioms norm_mul

end LeanProofs.IPRA.Algebra.NormPositive
