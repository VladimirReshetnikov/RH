import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.Mobius
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul
import IPRADerivations.Combinatorics.LegendreFact
import IPRADerivations.Combinatorics.LegendreDigits

/-!
# Kummer's formula in digit-sum form

Packet: `diophantine-number-theory/number_theory_ipra_2026-11-22`, `chapters/elementary.tex`, Theorem `el:kummer`,
the displayed identity `(p − 1) v_p(C(n, k)) = s_p(k) + s_p(n − k) − s_p(n)`.

With `n = a + b`, `k = a` and the digit sum `s_p(m) = ∑_{j<m} (⌊m/p^j⌋ mod p)` of `LegendreDigits`, the identity
is stated without subtraction:

    (p − 1) · v_p(C(a + b, a)) + s_p(a + b) = s_p(a) + s_p(b)                       (**`kummer_digits`**).

It follows from `C(a + b, a) · a! · b! = (a + b)!` (`BinomialIdentities.binom_eq`), additivity of the valuation
(`ValuationMul.val_mul`), and Legendre's formula in the two forms `LegendreFact.legendre_fact` and
`LegendreDigits.legendre_digits`, which together give `s_p(m) + (p − 1) v_p(m!) = m` (`legendre_sum`).

The reading of the right side as `(p − 1)` times the number of carries (the carry array of the base-`p`
addition) is not formalized.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Combinatorics.KummerDigits

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_binom_factorials)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (legendre_digits)
open LeanProofs.IPRA.Combinatorics.LegendreFact (legendre_fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

/-- The digit sum `s_p(m)`. -/
abbrev ds (p m : PTm n) : PTm n := ap2 (sumF LegendreDigits.dB) m (pairT p m)

/-- `s_p(m) + (p − 1) v_p(m!) = m` for a prime `p`. -/
theorem legendre_sum {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (m : PTm n) :
    Γ ⊢[PRAAx] ds p m + monus p one * val p (fact m) ≐ m :=
  (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (legendre_fact hp m))).eqTrans (legendre_digits (prime_two hp) m)

/-- For every `t < p`, Legendre's identity gives `t v_p(d!) ≤ d`. -/
theorem mul_val_fact_le (p d t : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] lt t p) :
    Γ ⊢[PRAAx] le (t * val p (fact d)) d := by
  have width : Γ ⊢[PRAAx] le t (monus p one) := by
    apply le_of_add_le_add_right (c := one)
    exact le_congr (by ipra_ring) ((eq_add_of_le (le_trans Common.one_le_two hp.andE₁)).eqTrans
      (add_comm _ _)) ht
  exact le_trans (mul_le_mul_right _ width)
    (le_congr (.eqRefl _) (legendre_sum hp d) (le_add_left _ _))

theorem val_fact_le (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (val p (fact d)) d :=
  le_congr (one_mul _) (.eqRefl _) (mul_val_fact_le p d one hp hp.andE₁)

theorem kummer_alg {P Va Vb Vn Vc sa sb sn a b : PTm n} (vn : Γ ⊢[PRAAx] Vn ≐ (Va + Vb) + Vc)
    (ka : Γ ⊢[PRAAx] sa + P * Va ≐ a) (kb : Γ ⊢[PRAAx] sb + P * Vb ≐ b)
    (kn : Γ ⊢[PRAAx] sn + P * Vn ≐ a + b) : Γ ⊢[PRAAx] P * Vc + sn ≐ sa + sb := by
  ipra_lc natEq kn - natEq ka - natEq kb - 𝔞 P * natEq vn

/-- Factorial valuation at the two summands of the addition in Kummer's formula. -/
theorem val_binom_add {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (a b : PTm n) :
    Γ ⊢[PRAAx] val p (fact (a + b)) ≐ (val p (fact a) + val p (fact b)) + val p (binom (a + b) a) :=
  (val_binom_factorials hp (le_add_right a b)).eqTrans
    (congrAdd (congrAdd (.eqRefl _) (val_congr p (congrAp2 factF (add_monus' b a) (.eqRefl _)))) (.eqRefl _))

/-- **Kummer's formula**, digit-sum form: `(p − 1) v_p(C(a + b, a)) + s_p(a + b) = s_p(a) + s_p(b)`. -/
theorem kummer_digits {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (a b : PTm n) :
    Γ ⊢[PRAAx] monus p one * val p (binom (a + b) a) + ds p (a + b) ≐ ds p a + ds p b :=
  kummer_alg (val_binom_add hp a b) (legendre_sum hp a) (legendre_sum hp b) (legendre_sum hp (a + b))

end LeanProofs.IPRA.Combinatorics.KummerDigits
