import IPRADerivations.Core.IntCertificates
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.LogicTactics

/-!
# `R(3,3) ≤ 6` in iPRA

Packet: `combinatorics/ramsey_ipra`, `ramsey.tex`, Section "Graph bounds and two exact thresholds":
"In particular `R(3,3) ≤ C(4,2) = 6`". The derivation here is by counting (Goodman's identity) rather than by
the pivot argument, because the count is a single polynomial certificate:

* the colouring of the edges of `K_6` is given by terms `x i j` (red indicator) and `y i j` (blue indicator)
  for `i < j`, with `x i j * x i j ≐ x i j` and `x i j + y i j ≐ 1`;
* the indicator of a monochromatic triangle `{a, b, c}` is `mono = x_ab x_ac x_bc + y_ab y_ac y_bc`;
* `quad`: `5 r ≤ r² + 6` for every natural term, that is `(r − 2)(r − 3) ≥ 0`, by a case split on `r ≤ 2`;
* `goodman`: `2 ≤ ∑ mono` over the twenty triangles, from the identity
  `2 ∑ mono − 4 − ∑_v (r_v² − 5 r_v + 6) = 2 ∑_e (x_e − x_e²)`, where `r_v` is the red degree of `v`;
* `pos_of_sum`: a sum of terms that is at least one has a positive term, as an object-level disjunction
  (`anyPos`);
* `ramsey33`: some triangle has a positive indicator;
* `tri_cases`: a positive indicator means that all three red indicators or all three blue indicators are
  positive.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.RamseyTriangle

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The sum of a list of terms. -/
def sumL : List (PTm n) → PTm n
  | [] => zero
  | a :: L => a + sumL L

/-- Some term of the list is positive. -/
def anyPos : List (PTm n) → Fm PTm n
  | [] => Fm.bot
  | a :: L => lt zero a ⋎ anyPos L

/-- A sum that is at least one has a positive term. -/
theorem pos_of_sum : {Γ : List (Fm PTm n)} → (L : List (PTm n)) → (Γ ⊢[PRAAx] le (succ zero) (sumL L)) →
    (Γ ⊢[PRAAx] anyPos L)
  | _, [], h => not_succ_le_self zero _ h
  | Γ, a :: L, h => by
    show Γ ⊢[PRAAx] lt zero a ⋎ anyPos L
    ipra_rcases (lt_or_le zero a) as hp | ha with *
    · exact .orI₁ hp
    · dsimp only [sumL] at h
      exact .orI₂ (pos_of_sum L (by ipra_le!))

/-- `(r − 2)(r − 3) ≥ 0` for a natural term: `5 r ≤ r² + 6`. -/
theorem quad (r : PTm n) : Γ ⊢[PRAAx] le (num 5 * r) (r * r + num 6) := by
  ipra_rcases (lt_or_le (num 2) r) as h | h <;> ipra_le sl h * (sl h + 1)

/-- The indicator of a monochromatic triangle. -/
def mono (x y : Fin 6 → Fin 6 → PTm n) (a b c : Fin 6) : PTm n :=
  x a b * x a c * x b c + y a b * y a c * y b c

/-- The twenty triangles of `K_6`. -/
def tris (x y : Fin 6 → Fin 6 → PTm n) : List (PTm n) :=
  [mono x y 0 1 2, mono x y 0 1 3, mono x y 0 1 4, mono x y 0 1 5,
    mono x y 0 2 3, mono x y 0 2 4, mono x y 0 2 5, mono x y 0 3 4,
    mono x y 0 3 5, mono x y 0 4 5, mono x y 1 2 3, mono x y 1 2 4,
    mono x y 1 2 5, mono x y 1 3 4, mono x y 1 3 5, mono x y 1 4 5,
    mono x y 2 3 4, mono x y 2 3 5, mono x y 2 4 5, mono x y 3 4 5]

/-- Goodman's count: every red/blue colouring of the edges of `K_6` has at least two monochromatic
triangles. -/
theorem goodman (x y : Fin 6 → Fin 6 → PTm n) (hx : ∀ i j, Γ ⊢[PRAAx] x i j * x i j ≐ x i j)
    (hy : ∀ i j, Γ ⊢[PRAAx] x i j + y i j ≐ succ zero) : Γ ⊢[PRAAx] le (num 2) (sumL (tris x y)) := by
  have q0 := quad (Γ := Γ) (x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5)
  have q1 := quad (Γ := Γ) (x 0 1 + x 1 2 + x 1 3 + x 1 4 + x 1 5)
  have q2 := quad (Γ := Γ) (x 0 2 + x 1 2 + x 2 3 + x 2 4 + x 2 5)
  have q3 := quad (Γ := Γ) (x 0 3 + x 1 3 + x 2 3 + x 3 4 + x 3 5)
  have q4 := quad (Γ := Γ) (x 0 4 + x 1 4 + x 2 4 + x 3 4 + x 4 5)
  have q5 := quad (Γ := Γ) (x 0 5 + x 1 5 + x 2 5 + x 3 5 + x 4 5)
  have ex : ∀ i j, Groth.ι (Q.mk Γ (x i j)) ^ 2 = Groth.ι (Q.mk Γ (x i j)) := fun i j => by
    have _ := hx i j; ipra_alg
  have ey : ∀ i j, Groth.ι (Q.mk Γ (y i j)) = 1 - Groth.ι (Q.mk Γ (x i j)) := fun i j => by
    have _ := hy i j; ipra_alg
  apply le_of_two_mul
  refine le_of_comb (sl q0 + sl q1 + sl q2 + sl q3 + sl q4 + sl q5) ?_ (by ipra_nonneg)
  simp only [sl_def, tris, sumL, mono]
  ipra_simps
  simp only [ey]
  linear_combination (-2) * (ex 0 1 + ex 0 2 + ex 0 3 + ex 0 4 + ex 0 5 + ex 1 2 + ex 1 3 +
    ex 1 4 + ex 1 5 + ex 2 3 + ex 2 4 + ex 2 5 + ex 3 4 + ex 3 5 + ex 4 5)

/-- `R(3,3) ≤ 6`: some triangle of a red/blue colouring of `K_6` has a positive monochromatic indicator. -/
theorem ramsey33 (x y : Fin 6 → Fin 6 → PTm n) (hx : ∀ i j, Γ ⊢[PRAAx] x i j * x i j ≐ x i j)
    (hy : ∀ i j, Γ ⊢[PRAAx] x i j + y i j ≐ succ zero) : Γ ⊢[PRAAx] anyPos (tris x y) :=
  pos_of_sum _ (by have h := goodman x y hx hy; ipra_le!)

theorem pos_left {a b : PTm n} (h : Γ ⊢[PRAAx] lt zero (a * b)) : Γ ⊢[PRAAx] lt zero a := by ipra_pos

theorem pos_right {a b : PTm n} (h : Γ ⊢[PRAAx] lt zero (a * b)) : Γ ⊢[PRAAx] lt zero b := by ipra_pos

/-- A positive indicator: all three red indicators or all three blue indicators are positive. -/
theorem tri_cases {a b c a' b' c' : PTm n} (h : Γ ⊢[PRAAx] lt zero (a * b * c + a' * b' * c')) :
    Γ ⊢[PRAAx] ((lt zero a ⋏ lt zero b) ⋏ lt zero c) ⋎ ((lt zero a' ⋏ lt zero b') ⋏ lt zero c') := by
  ipra_rcases (lt_or_le zero (a * b * c)) as hp | hle with *
  · exact .orI₁ (by ipra_split! <;> ipra_pos)
  · have hp : (le (a * b * c) zero :: Γ) ⊢[PRAAx] lt zero (a' * b' * c') := by ipra_le!
    exact .orI₂ (by ipra_split! <;> ipra_pos)

end LeanProofs.IPRA.Combinatorics.RamseyTriangle
