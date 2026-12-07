import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.RootCount
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading
import IPRADerivations.AnalyticNumberTheory.Riemann.DiscreteForms

/-!
# Standard reading of the programs in the arithmetic sentence `RiemannIPRA.GRH`

This module reads, in the standard natural numbers, the primitive recursive programs from which the
literal sentence `RiemannIPRA.GRH` is built. All statements are ordinary Lean statements about natural
numbers; object derivations are used only through soundness of the standard model.

* `productValue m x` is the value of the compiled prime product `A_m(x)`, and `productValue_eq`
  writes it as a product over the primes `p ≤ x` and the layers `k = j + 1` with `p ^ k ≤ x` of
  `p ^ layerExponent m p k`.
* `layerExponent m p k` is the value of the compiled factor-degree exponent
  `rootDegree(m, 0, 0, 1, p, k)`. For a prime `p` it is at most `m` (`layerExponent_le`), and in the
  first layer it equals `gcd(m, p - 1)` when `1 ≤ m` (`layerExponent_one`).
* `literal_gap_bound` is the content of the literal sentence: for every `d` and `t`, with
  `m = d + 1` and `n = t + 100`, the distance between `log2 (A_m(2n))` and `2 * log2 (A_m(n))`,
  squared, is at most `n * (4000 * (m + 1)^4 * (1 + log2 (2n))^2)^2`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardProgram

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound packetArgs grh_reading primeProduct logProduct allowance)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.Discrete
  (Data args3 delta read_test apply3 apply5)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage
open StandardArithmetic StandardEuclideanReading

/-- The value of the compiled factor-degree exponent `rootDegree(m, 0, 0, 1, p, k)`. -/
def layerExponent (m p k : ℕ) : ℕ :=
  value PacketPolynomial.rootDegree (six m 0 0 1 p k)

/-- The value of the compiled prime product `A_m(x)` of the arithmetic sentence. -/
def productValue (m x : ℕ) : ℕ := value primeProduct (packetArgs m 0 0 1 x)

/-! ## Evaluation of the object terms that occur in the cited derivations -/

private theorem eval_numeral {k : ℕ} (j : ℕ) (e : Fin k → ℕ) : termValue (num j : PTm k) e = j := by
  induction j with
  | zero => exact eval_zero e
  | succ j ih => simp only [num, eval_succ, ih]

private theorem eval_primeTest {k : ℕ} (p : PTm k) (e : Fin k → ℕ) :
    termValue (ap1 primeCode p) e = value primeCode (fun _ => termValue p e) := by
  change value primeCode (fun i => termValue ((![p] : Fin 1 → PTm k) i) e) = _
  congr 1
  funext i
  fin_cases i
  rfl

private theorem eval_rootDegree {k : ℕ} (m p j : PTm k) (e : Fin k → ℕ) :
    termValue (app PacketPolynomial.rootDegree (six m zero zero (succ zero) p j)) e =
      layerExponent (termValue m e) (termValue p e) (termValue j e) := by
  change value PacketPolynomial.rootDegree
    (fun i => termValue (six m zero zero (succ zero) p j i) e) = _
  unfold layerExponent
  congr 1
  funext i
  rcases casesSix i with h | h | h | h | h | h <;> subst i <;> rfl

/-! ## The prime test -/

/-- The compiled prime test is positive exactly at the primes. -/
theorem primeCode_ne_zero_iff (p : ℕ) : value primeCode (fun _ => p) ≠ 0 ↔ Nat.Prime p := by
  constructor
  · intro h
    let e : Fin 1 → ℕ := fun _ => p
    have hctx : naturalTerms.Holds (le (succ zero) (ap1 primeCode (var 0 : PTm 1))) e := by
      rw [holds_le, eval_primeTest]
      change 1 ≤ value primeCode (fun _ => p)
      omega
    have hd : [le (succ zero) (ap1 primeCode (var 0 : PTm 1))] ⊢[PRAAx] Primes.prime (var 0) :=
      prime_of_test Prf.hyp0
    exact prime_of_holds_prime (var 0 : PTm 1) e (naturalTerms_sound hd e (by simpa using hctx))
  · intro hp
    have h1 : value primeCode (fun _ => p) = 1 := by
      refine (value_primeCode _).2 ⟨hp.two_le, fun d hd hlt hmod => ?_⟩
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hp).1 hdvd with h | h <;> omega
    omega

/-! ## The factor-degree exponent -/

/-- At a prime `p` the compiled exponent `rootDegree(m, 0, 0, 1, p, k)` is at most `m`, in every
layer `k`. -/
theorem layerExponent_le (m k : ℕ) {p : ℕ} (hp : Nat.Prime p) : layerExponent m p k ≤ m := by
  have hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound :=
    degree_of_factor (factor_of_word factor_word_bound)
  let e : Fin 3 → ℕ := ![k, p, m]
  have h := naturalTerms_sound hdeg e (by simp)
  have hpc : naturalTerms.Holds (le (succ zero) (ap1 primeCode (var 1 : PTm 3))) e := by
    rw [holds_le, eval_primeTest]
    change 1 ≤ value primeCode (fun _ => p)
    have := (primeCode_ne_zero_iff p).2 hp
    omega
  have hle := (holds_le _ _ e).1 (h hpc)
  rw [eval_rootDegree] at hle
  exact hle

/-- At a prime `p` and for `1 ≤ m`, the first-layer exponent `rootDegree(m, 0, 0, 1, p, 1)` is
`gcd(m, p - 1)`. -/
theorem layerExponent_one {m p : ℕ} (hm : 1 ≤ m) (hp : Nat.Prime p) :
    layerExponent m p 1 = Nat.gcd m (p - 1) := by
  let e : Fin 2 → ℕ := ![m, p]
  let Γ : List (Fm PTm 2) :=
    [le (succ zero) (ap1 primeCode (var 1)), le (num 2) (var 1), le (succ zero) (var 0)]
  have hd : Γ ⊢[PRAAx] app PacketPolynomial.rootDegree
      (six (var 0) zero zero (succ zero) (var 1) (succ zero)) ≐ gcd (var 0) (monus (var 1) (succ zero)) :=
    root_degree_one (m := (var 0 : PTm 2)) (p := var 1) Prf.hyp0 Prf.hyp1 hyp2
  have hΓ : ∀ B ∈ Γ, naturalTerms.Holds B e := by
    intro B hB
    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl
    · rw [holds_le, eval_primeTest]
      change 1 ≤ value primeCode (fun _ => p)
      have := (primeCode_ne_zero_iff p).2 hp
      omega
    · rw [holds_le, eval_numeral]
      exact hp.two_le
    · rw [holds_le]
      exact hm
  have h : termValue (app PacketPolynomial.rootDegree
      (six (var 0) zero zero (succ zero) (var 1) (succ zero))) e =
      termValue (gcd (var 0) (monus (var 1) (succ zero))) e := naturalTerms_sound hd e hΓ
  have hpos : 0 < termValue (monus (var 1 : PTm 2) (succ zero)) e := by
    rw [eval_monus]
    change 0 < p - 1
    have := hp.two_le
    omega
  rw [eval_rootDegree, eval_gcd _ _ _ hpos, eval_monus] at h
  exact h

/-! ## The compiled product, its binary logarithm and the allowance -/

private theorem sixArg {ctx : List String} (f : PR 6) (a b c d u w : E ctx) (e) :
    denote (call f [a, b, c, d, u, w]) e =
      value f (six (denote a e) (denote b e) (denote c e) (denote d e) (denote u e) (denote w e)) := by
  change value f _ = _
  congr 1
  funext i
  rcases casesSix i with h | h | h | h | h | h <;> subst i <;> rfl

/-- The compiled prime product is the product, over the primes `p ≤ x` and the layers `j + 1` with
`j < log2 x` and `p ^ (j + 1) ≤ x`, of `p ^ layerExponent m p (j + 1)`. -/
theorem productValue_eq (m x : ℕ) :
    productValue m x = ∏ p ∈ Finset.range (x + 1), if Nat.Prime p then
      ∏ j ∈ Finset.range (Nat.log2 x),
        (if p ^ (j + 1) ≤ x then p ^ layerExponent m p (j + 1) else 1) else 1 := by
  unfold productValue primeProduct
  rw [value_program]
  simp only [ev_prod, ev_ite, ev_call1, value_logCode, ev_le, ev_pow, ev_add, sixArg]
  refine Finset.prod_congr rfl fun p _ => ?_
  change (if value primeCode (fun _ => p) = 0 then 1 else
    ∏ j ∈ Finset.range (Nat.log2 x),
      if (if p ^ (j + 1) ≤ x then 1 else 0) = 0 then 1 else p ^ layerExponent m p (j + 1)) = _
  by_cases hp : Nat.Prime p
  · rw [if_neg ((primeCode_ne_zero_iff p).2 hp), if_pos hp]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : p ^ (j + 1) ≤ x <;> simp [hj]
  · rw [if_neg hp, if_pos]
    by_contra h
    exact hp ((primeCode_ne_zero_iff p).1 h)

/-- The compiled `logProduct` is the floor binary logarithm of the compiled prime product. -/
theorem logProduct_value (m x : ℕ) :
    value logProduct (packetArgs m 0 0 1 x) = Nat.log2 (productValue m x) := by
  unfold logProduct
  rw [value_program]
  simp only [ev_call1, apply5, value_logCode]
  rfl

/-- The compiled allowance at height `0` is `4000 * (m + 1)^4 * (1 + log2 (2n))^2`. -/
theorem allowance_value (m n : ℕ) :
    value allowance (args3 m 0 n) = 4000 * (m + 1) ^ 4 * (1 + Nat.log2 (2 * n)) ^ 2 := by
  unfold allowance
  rw [value_program]
  simp only [ev_mul, ev_pow, ev_add, ev_call1, value_logCode]
  change 1000 * (m + 1) ^ 4 * (0 + 2) ^ 2 * (1 + Nat.log2 (2 * n)) ^ 2 = _
  ring

/-! ## The literal sentence -/

/-- The content of the literal sentence `RiemannIPRA.GRH` in the standard natural numbers: for
every degree offset `d` and cutoff offset `t`, with `m = d + 1` and `n = t + 100`, the natural-number
distance between `log2 (A_m(2n))` and `2 * log2 (A_m(n))` has square at most
`n * (4000 * (m + 1)^4 * (1 + log2 (2n))^2)^2`. -/
theorem literal_gap_bound (h : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) (d t : ℕ) :
    delta (Nat.log2 (productValue (d + 1) (2 * (t + 100))))
        (2 * Nat.log2 (productValue (d + 1) (t + 100))) ^ 2 ≤
      (t + 100) * (4000 * (d + 1 + 1) ^ 4 * (1 + Nat.log2 (2 * (t + 100))) ^ 2) ^ 2 := by
  have h0 := grh_reading.1 h d t
  have h1 := (read_test ⟨d, 0, 0, 1⟩ t).1 h0
  unfold Data.test Data.gap Data.cost Data.logP at h1
  simp only [logProduct_value, allowance_value] at h1
  exact h1

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForwardProgram
