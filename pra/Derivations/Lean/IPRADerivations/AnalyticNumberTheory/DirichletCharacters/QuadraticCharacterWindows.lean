import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.WeightedCharacterWindows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticOrthogonality
import IPRADerivations.Analysis.Exponential.RationalPowers.RootWeight

/-!
# Quadratic character windows

For an odd prime `p`, each sign occurs `⌊p/2⌋` times in one period.
By Abel summation this same count, multiplied by the first weight,
bounds any weighted window with nonincreasing natural weights.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open AbsDiff (absd)

variable {d : Nat} {Γ : List (Fm PTm d)}

/-- The periodic reading of the quadratic character: `perB quadP (n, ⟨p, p⟩) = quadP(n mod p, p)`. -/
theorem quad_per_at (n p : PTm d) : Γ ⊢[PRAAx] inst2 (perB quadP) n (pairT p p) ≐ inst2 quadP (rem n p) p :=
  perB_at quadP n p p

/-- Each unweighted prefix has absolute signed sum at most `⌊p/2⌋`. -/
theorem quad_partial_count {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (x : PTm d) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (perB quadP)) x (pairT p p)) (ap2 (sumF (perB quadM)) x (pairT p p))) (half p) :=
  le_congr (.eqRefl _) (quad_orth_neg hp hodd)
    (real_char_prefix_budget quadP quadM (prime_eq_succ_pred hp) (quad_bound p) (quad_orth hp hodd) x).andE₁

/-- The original unweighted prefix estimate. -/
theorem quad_partial_le {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (x : PTm d) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (perB quadP)) x (pairT p p)) (ap2 (sumF (perB quadM)) x (pairT p p))) p := by
  have h := le_of_eq_add (half_par (Γ := Γ) p)
  ipra_le sl (quad_partial_count hp hodd x) + sl h + 𝔞 (half p)

/-- Compare the count with the factor in the original weighted truncation estimates. -/
theorem quad_count_le_budget (p : PTm d) : Γ ⊢[PRAAx] le (half p) (two * p) := by
  have h := le_of_eq_add (half_par (Γ := Γ) p)
  ipra_le sl h + 𝔞 (half p) + 𝔞 p

/-- The bound for `s ≤ n < s + R`, including the empty window. -/
theorem quad_weighted_window_count (G : PTm 2) {p z : PTm d}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (s R : PTm d) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tailB quadP G)) R (pairT (pairT s (pairT p p)) (pairT s z)))
        (ap2 (sumF (tailB quadM G)) R (pairT (pairT s (pairT p p)) (pairT s z))))
      (half p * inst2 G s z) :=
  le_congr (.eqRefl _) (congrMul (quad_orth_neg hp hodd) (.eqRefl _))
    (window_tail_count quadP quadM G (prime_eq_succ_pred hp) (quad_orth hp hodd) hG s R)

/-- The summand of the quadratic window: `χp((s + i) mod p, p) · ⌊2^k (s + i)^(−a/b)⌋`. -/
theorem quad_tail_at (χ : PTm 2) (i s p K a b : PTm d) :
    Γ ⊢[PRAAx] inst2 (tailB χ rwG) i (pairT (pairT s (pairT p p)) (pairT s (pairT K (pairT a b)))) ≐
      inst2 χ (rem (s + i) p) p * rootWeight K a b (s + i) :=
  (tailB_at χ rwG i s p p (pairT K (pairT a b))).eqTrans (congrMul (.eqRefl _) (rwG_at K a b (s + i)))

/-- Specialize to the dyadic weights `w(n) = ⌊2^K n^(−a/b)⌋`. -/
theorem quad_tail_count {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b s R : PTm d) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tailB quadP rwG)) R (pairT (pairT s (pairT p p)) (pairT s (pairT K (pairT a b)))))
        (ap2 (sumF (tailB quadM rwG)) R (pairT (pairT s (pairT p p)) (pairT s (pairT K (pairT a b))))))
      (half p * rootWeight K a b s) :=
  le_congr (.eqRefl _) (congrMul (.eqRefl _) (rwG_at K a b s))
    (quad_weighted_window_count rwG hp hodd (rwG_anti (pairT K (pairT a b))) s R)

/-- The original bound for the inclusive range `0 ≤ i ≤ L`. -/
theorem quad_tail {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b s L : PTm d) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tailB quadP rwG)) (succ L) (pairT (pairT s (pairT p p)) (pairT s (pairT K (pairT a b)))))
        (ap2 (sumF (tailB quadM rwG)) (succ L) (pairT (pairT s (pairT p p)) (pairT s (pairT K (pairT a b))))))
      (two * p * rootWeight K a b s) :=
  le_trans (quad_tail_count hp hodd K a b s (succ L)) (mul_le_mul_right _ (quad_count_le_budget p))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
