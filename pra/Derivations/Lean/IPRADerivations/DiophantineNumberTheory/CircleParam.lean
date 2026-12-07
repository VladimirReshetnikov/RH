import IPRADerivations.DiophantineNumberTheory.ConicNonzero
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.OrderTactics

/-!
# The unit circle `X² + Y² = Z²`

Packet: `diophantine-number-theory/diophantine_geometry_ipra`, Section `sec:conics`, "The unit circle": the
parametrization `[s : t] ↦ [s² − t² : 2st : s² + t²]` (its defining identity is in `Identities`), its inverse and
the exact common divisor of the coordinates.

* `circle_exceptional`: "if `Z + X = 0`, the conic equation gives `Y² = 0` and hence `Y = 0`";
* `circle_recover`: "substitution into the parametrization, followed by use of `X² + Y² = Z²`, recovers
  `[X : Y : Z]`": with `s = Z + X`, `t = Y` the image is `2s (X, Y, Z)`;
* `circle_gcd_two`: "any common divisor divides `2s²` and `2t²`, and `gcd(s², t²) = 1` therefore makes it divide
  `2`" (natural coordinates with `D + t² = s²`, `D = s² − t²`);
* `circle_both_odd`: "If the inputs are both odd, all three coordinates are even";
* `circle_mixed_parity`: "if their parities differ, the ... third [is] odd";
* `circle_le_D`, `circle_le_2st`: "`|s² − t²| ≤ s² + t²` and `|2st| ≤ s² + t²`", so the height is `(s² + t²)/ε`.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.CircleParam

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.ConicNonzero (zt_sq_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.ConicGcd (dvd_of_coprime_pair coprime_squares)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Signed identities -/

/-- `X² + Y² = Z²` and `Z + X = 0` give `Y = 0`. -/
theorem circle_exceptional {X Y Z : ZT n} (h : Γ ⊢[PRAAx] ZT.eq (X * X + Y * Y) (Z * Z))
    (hz : Γ ⊢[PRAAx] ZT.eq (Z + X) (ZT.natLit 0)) : Γ ⊢[PRAAx] ZT.eq Y (ZT.natLit 0) :=
  zt_sq_zero (by ipra_alg)

/-- With `s = Z + X`, `t = Y` on `X² + Y² = Z²`: `(s² − t², 2st, s² + t²) = 2s (X, Y, Z)`. -/
theorem circle_recover {X Y Z : ZT n} (h : Γ ⊢[PRAAx] ZT.eq (X * X + Y * Y) (Z * Z)) :
    (Γ ⊢[PRAAx] ZT.eq ((Z + X) * (Z + X) - Y * Y) (ZT.natLit 2 * (Z + X) * X)) ∧
    (Γ ⊢[PRAAx] ZT.eq (ZT.natLit 2 * (Z + X) * Y) (ZT.natLit 2 * (Z + X) * Y)) ∧
    (Γ ⊢[PRAAx] ZT.eq ((Z + X) * (Z + X) + Y * Y) (ZT.natLit 2 * (Z + X) * Z)) := by
  ipra_alg

/-! ## The common divisor `ε` -/

theorem two_pos : Γ ⊢[PRAAx] num 2 ≐ succ (pred (num 2)) := congrSucc (pred_succ (num 1)).eqSymm

/-- A common divisor of `s² − t²` and `s² + t²` divides `2`, when `gcd(s, t) = 1` (here `D = s² − t²`). -/
theorem circle_gcd_two {g s t D : PTm n} (hg : Γ ⊢[PRAAx] g ≐ succ (pred g)) (hs : Γ ⊢[PRAAx] s ≐ succ (pred s))
    (ht : Γ ⊢[PRAAx] t ≐ succ (pred t)) (hst : Γ ⊢[PRAAx] gcd s t ≐ one) (hD : Γ ⊢[PRAAx] D + t * t ≐ s * s)
    (h1 : Γ ⊢[PRAAx] dvd g D) (h3 : Γ ⊢[PRAAx] dvd g (s * s + t * t)) : Γ ⊢[PRAAx] dvd g (num 2) :=
  dvd_of_coprime_pair hg (dvd_congr (by ipra_alg) (dvd_add' hg h3 h1))
    (dvd_sub' hg (dvd_congr (by ipra_alg) h3) h1) (coprime_squares hs ht hst)

/-- Both inputs odd: all three coordinates are even. -/
theorem circle_both_odd {s t a b D : PTm n} (hs : Γ ⊢[PRAAx] s ≐ num 2 * a + one)
    (ht : Γ ⊢[PRAAx] t ≐ num 2 * b + one) (hD : Γ ⊢[PRAAx] D + t * t ≐ s * s) :
    Γ ⊢[PRAAx] dvd (num 2) D ⋏ (dvd (num 2) (num 2 * s * t) ⋏ dvd (num 2) (s * s + t * t)) :=
  have hsum : Γ ⊢[PRAAx] dvd (succ (num 1)) (D + num 4 * (b * b + b)) := dvd_of_eq (w := num 2 * (a * a + a)) (by ipra_alg)
  .andI (dvd_sub hsum (dvd_of_eq (w := num 2 * (b * b + b)) (by ipra_alg)))
    (.andI (dvd_of_eq (w := s * t) (by ipra_alg))
      (dvd_of_eq (w := num 2 * (a * a + a + b * b + b) + one) (by ipra_alg)))

/-- Inputs of opposite parity: `s² + t²` is odd. -/
theorem circle_mixed_parity {s t a b : PTm n} (hs : Γ ⊢[PRAAx] s ≐ num 2 * a)
    (ht : Γ ⊢[PRAAx] t ≐ num 2 * b + one) : Γ ⊢[PRAAx] neg (dvd (num 2) (s * s + t * t)) := by
  have r : Γ ⊢[PRAAx] rem (s * s + t * t) (succ (num 1)) ≐ one :=
    (div_mod_unique (q := num 2 * (a * a + b * b + b)) (by ipra_alg) (by ipra_le!)).andE₂
  exact .impI (succ_ne_zero (r.wk.eqSymm.eqTrans (Prf.hyp0 : (dvd (num 2) (s * s + t * t) :: Γ) ⊢[PRAAx] _)))

/-! ## The height -/

/-- `s² − t² ≤ s² + t²`. -/
theorem circle_le_D {s t D : PTm n} (hD : Γ ⊢[PRAAx] D + t * t ≐ s * s) : Γ ⊢[PRAAx] le D (s * s + t * t) := by
  ipra_le!

/-- `2st ≤ s² + t²` (for `s = t + u`). -/
theorem circle_le_2st {s t u : PTm n} (hu : Γ ⊢[PRAAx] s ≐ t + u) :
    Γ ⊢[PRAAx] le (num 2 * s * t) (s * s + t * t) :=
  le_of_eq_add (d := u * u) (by ipra_alg)

end LeanProofs.IPRA.DiophantineNumberTheory.CircleParam
