import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SumReindex
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.BinderTactics

/-!
# The floor inequality of the super-Catalan numbers (`catalan_numbers_ipra_2026-11-16`, (7.15))

Packet: `combinatorics/catalan_numbers_ipra_2026-11-16`, Subsection "Super-Catalan integers":
for `S(m, n) = (2m)! (2n)! / (m! n! (m + n)!)` (7.14), "for every prime power `a = p^j`,
`⌊2m/a⌋ + ⌊2n/a⌋ ≥ ⌊m/a⌋ + ⌊n/a⌋ + ⌊(m + n)/a⌋` (7.15). After removing integer parts, this is
`⌊2u⌋ + ⌊2v⌋ ≥ ⌊u + v⌋` for `0 ≤ u, v < 1`, verified by the four cases `u < 1/2` or `u ≥ 1/2`,
and similarly for `v`."

The inequality is derived for every divisor `a ≥ 1` (not only prime powers), with
`m = a q_1 + r_1`, `n = a q_2 + r_2`:

* `two_quo_le`: `2 ⌊m/a⌋ ≤ ⌊2m/a⌋`;
* `two_quo_succ_le`: `2 ⌊m/a⌋ + 1 ≤ ⌊2m/a⌋` when `a ≤ 2 r_1` (the case `u ≥ 1/2`);
* `add_quo_lt`, `add_quo_ge`: `⌊(m + n)/a⌋` is `q_1 + q_2` when `r_1 + r_2 < a`, and
  `q_1 + q_2 + 1` when `a ≤ r_1 + r_2`;
* `half_cases`: `a ≤ r_1 + r_2` gives `a ≤ 2 r_1` or `a ≤ 2 r_2`;
* `super_floor`: (7.15).

Not derived: the summation of (7.15) over the powers of a prime with Legendre's formula, and
hence the integrality of `S(m, n)`.
-/

namespace LeanProofs.IPRA.Combinatorics.SuperCatalanFloor

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.SumReindex (le_quo_of_mul_le)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (quo_eq)

variable {k : ℕ} {Γ : List (Fm PTm k)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

alias succ_pos₁ := Common.succ_pos

/-- `2 ⌊m/a⌋ ≤ ⌊2m/a⌋`. -/
theorem two_quo_le (m a' : PTm k) :
    Γ ⊢[PRAAx] le (two * quo m (succ a')) (quo (two * m) (succ a')) :=
  le_quo_of_mul_le (succ_pos₁ a') (by ipra_le 2 * 𝔞 (rem m (succ a')) with 2 * natEq (Prf.andE₁ (div_mod (Γ := Γ) m a')))

/-- `2 ⌊m/a⌋ + 1 ≤ ⌊2m/a⌋` when the remainder is at least `a/2`. -/
theorem two_quo_succ_le {m a' : PTm k}
    (h : Γ ⊢[PRAAx] le (succ a') (two * rem m (succ a'))) :
    Γ ⊢[PRAAx] le (succ (two * quo m (succ a'))) (quo (two * m) (succ a')) :=
  le_quo_of_mul_le (succ_pos₁ a') (by ipra_le sl h with 2 * natEq (Prf.andE₁ (div_mod (Γ := Γ) m a')))

/-- No carry: `⌊(m + n)/a⌋ = ⌊m/a⌋ + ⌊n/a⌋`. -/
theorem add_quo_lt {m n a' : PTm k}
    (h : Γ ⊢[PRAAx] lt (rem m (succ a') + rem n (succ a')) (succ a')) :
    Γ ⊢[PRAAx] quo (m + n) (succ a') ≐ quo m (succ a') + quo n (succ a') := by
  refine quo_eq (succ_pos₁ a') ?_ h
  ipra_lc natEq (Prf.andE₁ (div_mod (Γ := Γ) m a')) + natEq (Prf.andE₁ (div_mod (Γ := Γ) n a'))

/-- A carry: `⌊(m + n)/a⌋ = ⌊m/a⌋ + ⌊n/a⌋ + 1`. -/
theorem add_quo_ge {m n a' : PTm k}
    (h : Γ ⊢[PRAAx] le (succ a') (rem m (succ a') + rem n (succ a'))) :
    Γ ⊢[PRAAx] quo (m + n) (succ a') ≐ succ (quo m (succ a') + quo n (succ a')) := by
  have d₁ := div_mod (Γ := Γ) m a'
  have d₂ := div_mod (Γ := Γ) n a'
  refine quo_eq (r := monus (rem m (succ a') + rem n (succ a')) (succ a')) (succ_pos₁ a') ?_ ?_
  · ipra_lc natEq (Prf.andE₁ d₁) + natEq (Prf.andE₁ d₂) + natEq (eq_add_of_le h)
  · ipra_le sl (Prf.andE₂ d₁) + sl (Prf.andE₂ d₂) + 1 with natEq (eq_add_of_le h)

/-- If two numbers sum to at least `a`, one of them is at least `a/2`. -/
theorem half_cases {r₁ r₂ a : PTm k} (h : Γ ⊢[PRAAx] le a (r₁ + r₂)) :
    Γ ⊢[PRAAx] le a (two * r₁) ⋎ le a (two * r₂) := by
  refine .orE (lt_or_le (two * r₁) a) ?_ (.orI₁ Prf.hyp0)
  ipra_branch h₁ with [h]
  refine .orE (lt_or_le (two * r₂) a) ?_ (.orI₂ Prf.hyp0)
  ipra_branch h₂ with [h₁, h]
  exact not_succ_le_self zero _ (by ipra_le sl h₁ + sl h₂ + 2 * sl h + 1)

/-- The case without a carry. -/
theorem case_lt {m n a' : PTm k}
    (h : Γ ⊢[PRAAx] lt (rem m (succ a') + rem n (succ a')) (succ a')) :
    Γ ⊢[PRAAx] le (quo m (succ a') + quo n (succ a') + quo (m + n) (succ a'))
      (quo (two * m) (succ a') + quo (two * n) (succ a')) := by
  ipra_le sl (two_quo_le (Γ := Γ) m a') + sl (two_quo_le (Γ := Γ) n a') with -natEq (add_quo_lt h)

/-- The case with a carry, the first remainder being at least `a/2`. -/
theorem case_ge₁ {m n a' : PTm k}
    (h : Γ ⊢[PRAAx] le (succ a') (rem m (succ a') + rem n (succ a')))
    (h₁ : Γ ⊢[PRAAx] le (succ a') (two * rem m (succ a'))) :
    Γ ⊢[PRAAx] le (quo m (succ a') + quo n (succ a') + quo (m + n) (succ a'))
      (quo (two * m) (succ a') + quo (two * n) (succ a')) := by
  ipra_le sl (two_quo_succ_le h₁) + sl (two_quo_le (Γ := Γ) n a') with -natEq (add_quo_ge h)

/-- The case with a carry, the second remainder being at least `a/2`. -/
theorem case_ge₂ {m n a' : PTm k}
    (h : Γ ⊢[PRAAx] le (succ a') (rem m (succ a') + rem n (succ a')))
    (h₂ : Γ ⊢[PRAAx] le (succ a') (two * rem n (succ a'))) :
    Γ ⊢[PRAAx] le (quo m (succ a') + quo n (succ a') + quo (m + n) (succ a'))
      (quo (two * m) (succ a') + quo (two * n) (succ a')) := by
  ipra_le sl (two_quo_le (Γ := Γ) m a') + sl (two_quo_succ_le h₂) with -natEq (add_quo_ge h)

/-- (7.15): `⌊m/a⌋ + ⌊n/a⌋ + ⌊(m + n)/a⌋ ≤ ⌊2m/a⌋ + ⌊2n/a⌋` for every `a ≥ 1`. -/
theorem super_floor (m n a' : PTm k) :
    Γ ⊢[PRAAx] le (quo m (succ a') + quo n (succ a') + quo (m + n) (succ a'))
      (quo (two * m) (succ a') + quo (two * n) (succ a')) :=
  .orE (lt_or_le (rem m (succ a') + rem n (succ a')) (succ a')) (case_lt Prf.hyp0)
    (.orE (half_cases Prf.hyp0) (case_ge₁ Prf.hyp1 Prf.hyp0) (case_ge₂ Prf.hyp1 Prf.hyp0))

/-- (7.15) as a closed sentence. Variables: `0 = m`, `1 = n`, `2 = a − 1`. -/
theorem super_floor_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (le (quo (var 0) (succ (var 2)) + quo (var 1) (succ (var 2)) +
        quo (var 0 + var 1) (succ (var 2)))
      (quo (two * var 0) (succ (var 2)) + quo (two * var 1) (succ (var 2)))) :=
  closeUniv 3 (super_floor _ _ _)

end LeanProofs.IPRA.Combinatorics.SuperCatalanFloor
