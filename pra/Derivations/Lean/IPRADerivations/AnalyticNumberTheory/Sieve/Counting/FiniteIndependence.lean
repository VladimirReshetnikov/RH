import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.AnalyticNumberTheory.Sieve.Counting.SievePeriod
import IPRADerivations.Core.BlockSum

/-!
# Exact finite independence of divisibility events

Packet: `diophantine-number-theory/number_theory_ipra_2026-11-22`, `chapters/analytic.tex`, Theorem
`an:independence`: in the uniform sample `0 ≤ n < M`, `M = ∏ p_i`, the events `p_i ∣ n` are independent; for
disjoint index sets `A`, `B`,

    #{n < M : p_i ∣ n (i ∈ A), p_j ∤ n (j ∈ B)} / M = ∏_{i ∈ A} 1/p_i · ∏_{j ∈ B} (1 − 1/p_j).

The two sets of primes are replaced by two coprime moduli `a` (the product over `A`) and `b` (the product over
`B`; "no `p_j` divides `n`" is `gcd(n, b) = 1`, and `∏ (p_j − 1) = φ(b)`), and the sample by any multiple
`N = a b c` of the period. For `a, b ≥ 1` with `gcd(a, b) = 1`:

* `tot_period`, `tot_blocks`: `∑_{k < N + b} [gcd(k, b) = 1] = ∑_{k < N} [gcd(k, b) = 1] + φ(b)`, hence
  `#{k < b c : gcd(k, b) = 1} = c φ(b)`;
* `cM_mul`: `#{n < a M : a ∣ n} = M`;
* `cop_mul_bit`: `[gcd(a k, b) = 1] = [gcd(k, b) = 1]`;
* **`joint_count`**: `#{n < a b c : a ∣ n, gcd(n, b) = 1} = c φ(b)`;
* `coprime_count`: `#{n < a b c : gcd(n, b) = 1} = a c φ(b)`;
* **`independence`**: `#(A ∩ B) · N = #A · #B`, with `#A = b c` the number of multiples of `a`.

The packet's proof is the Chinese remainder bijection; here the multiples of `a` are reindexed
(`SumReindex.reindex_eq`) and the residues modulo `b` are counted by periodicity.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.FiniteIndependence

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot count_multiples)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrEqb' zero_mul_l)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds (shift_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.SumReindex (riB inst2_riB reindex_eq cM)
open LeanProofs.IPRA.AnalyticNumberTheory.SieveRecursion (shift_cop)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePeriod (cop_period step_alg totient_period totient_tail)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Residues coprime to `b` -/

/-- `T(N; b) = #{k < N : gcd(k, b) = 1}`. -/
abbrev Tot (N b : PTm n) : PTm n := ap2 (sumF totBody) N b

theorem tp_zero (b : PTm n) : Γ ⊢[PRAAx] Tot (zero + b) b ≐ Tot zero b + phi b := by
  ipra_rw! [zero_add, sum_zero]

theorem tp_succ {x b : PTm n} (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (ih : Γ ⊢[PRAAx] Tot (x + b) b ≐ Tot x b + phi b) :
    Γ ⊢[PRAAx] Tot (succ x + b) b ≐ Tot (succ x) b + phi b := by
  dsimp only [Tot] at ih ⊢
  ipra_rw [succ_add x b, sum_succ', sum_succ', ih]; simp only [inst2_tot]; ipra_rw! [cop_period hb x]

/-- Variables: `0 = x`, `1 = b`. -/
abbrev tpF : Fm PTm 2 :=
  (var 1 ≐ succ (pred (var 1))) ⟶
    (ap2 (sumF totBody) (var 0 + var 1) (var 1) ≐ ap2 (sumF totBody) (var 0) (var 1) + phi (var 1))

/-- `T(N + b; b) = T(N; b) + φ(b)` for `b ≥ 1`. -/
theorem tot_period {b : PTm n} (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (x : PTm n) :
    Γ ⊢[PRAAx] Tot (x + b) b ≐ Tot x b + phi b :=
  totient_period hb x

theorem tp_open : ([] : List (Fm PTm 2)) ⊢[PRAAx] tpF :=
  .impI (tot_period Prf.hyp0 (var 0))

alias mul_succ_alg := LeanProofs.IPRA.mul_succ

theorem blk_alg {U' U ph c : PTm n} (a : Γ ⊢[PRAAx] U' ≐ U + ph) (ih : Γ ⊢[PRAAx] U ≐ c * ph) :
    Γ ⊢[PRAAx] U' ≐ succ c * ph := by
  ipra_lc natEq a + natEq ih

theorem tb_zero (b : PTm n) : Γ ⊢[PRAAx] Tot (b * zero) b ≐ zero * phi b := by
  ipra_rw! [mul_zero, sum_zero, zero_mul]

theorem tb_succ {c b : PTm n} (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (ih : Γ ⊢[PRAAx] Tot (b * c) b ≐ c * phi b) : Γ ⊢[PRAAx] Tot (b * succ c) b ≐ succ c * phi b := by
  ipra_rw [mul_succ_alg, tot_period hb, ih]; ipra_ring

/-- Variables: `0 = c`, `1 = b`. -/
abbrev tbF : Fm PTm 2 :=
  (var 1 ≐ succ (pred (var 1))) ⟶ (ap2 (sumF totBody) (var 1 * var 0) (var 1) ≐ var 0 * phi (var 1))

/-- `#{k < b c : gcd(k, b) = 1} = c φ(b)` for `b ≥ 1`. -/
theorem tot_blocks {b : PTm n} (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (c : PTm n) :
    Γ ⊢[PRAAx] Tot (b * c) b ≐ c * phi b := by
  ipra_rw [mul_comm b c, BlockSum.block_sum, ← sum_const_param c (phi b)]
  ipra_sum_congr [_hi] with [hb]
  ipra_rw [BlockSum.blk_at, totient_tail hb (mul_comm _ _)]

theorem tb_open : ([] : List (Fm PTm 2)) ⊢[PRAAx] tbF :=
  .impI (tot_blocks Prf.hyp0 (var 0))

/-! ## Multiples of `a` -/

/-- `#{n < a M : a ∣ n} = M` for `a ≥ 1`. -/
theorem cM_mul {a : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (M : PTm n) : Γ ⊢[PRAAx] cM (a * M) a ≐ M :=
  (count_multiples (j := a * M) ha).eqTrans (GcdFiber.quo_mul_ceil ha M)

/-- `[gcd(a k, b) = 1] = [gcd(k, b) = 1]` for `a, b ≥ 1` with `gcd(a, b) = 1`. -/
theorem cop_mul_bit {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hc : Γ ⊢[PRAAx] gcd a b ≐ one) (k : PTm n) :
    Γ ⊢[PRAAx] eqb (gcd (a * k) b) one ≐ eqb (gcd k b) one := by
  have _ := ha
  exact GcdFiber.eqb_iff (.impI (CoprimeModulus.cop_of_mul hb.wk Prf.hyp0))
    (.impI (CoprimeModulus.cop_mul hb.wk hc.wk Prf.hyp0))

/-! ## The joint count -/

/-- `[a ∣ m][gcd(m, b) = 1]`, over `0 = m`, `1 = ⟨a, b⟩`. -/
abbrev evB : PTm 2 := eqb (rem (var 0) (fstT (var 1))) zero * eqb (gcd (var 0) (sndT (var 1))) one

theorem ev_at (m a b : PTm n) :
    Γ ⊢[PRAAx] inst2 evB m (pairT a b) ≐ eqb (rem m a) zero * eqb (gcd m b) one := by
  ipra_eval [evB]

theorem ri_at (m a b : PTm n) :
    Γ ⊢[PRAAx] inst2 (riB totBody) m (pairT a b) ≐ eqb (rem m a) zero * eqb (gcd (quo m a) b) one := by
  rw [inst2_riB, inst2_tot]; ipra_pair_simp

/-- At each `m`: `[a ∣ m][gcd(m, b) = 1] = [a ∣ m][gcd(m/a, b) = 1]`. -/
theorem ev_pt {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hc : Γ ⊢[PRAAx] gcd a b ≐ one) (m : PTm n) :
    Γ ⊢[PRAAx] inst2 evB m (pairT a b) ≐ inst2 (riB totBody) m (pairT a b) := by
  ipra_rw [ev_at, ri_at]
  ipra_cases (eq_or_ne (rem m a) zero) as [hd, hn] with [ha, hb, hc]
  · exact congrMul (.eqRefl _)
      ((congrEqb' (congrGcd (eq_of_dvd' ha hd) (.eqRefl _)) (.eqRefl _)).eqTrans (cop_mul_bit ha hb hc (quo m a)))
  · ipra_rw! [eqb_of_ne hn]

/-- **The joint count**: `#{m < a b c : a ∣ m, gcd(m, b) = 1} = c φ(b)`. -/
theorem joint_count {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hc : Γ ⊢[PRAAx] gcd a b ≐ one) (c : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF evB) (a * (b * c)) (pairT a b) ≐ c * phi b := by
  have hc' := shift_cop hc
  have s : Γ ⊢[PRAAx] ap2 (sumF evB) (a * (b * c)) (pairT a b) ≐
      ap2 (sumF (riB totBody)) (a * (b * c)) (pairT a b) := by
    ipra_sum_congr [_hi] with [ha, hb]
    exact ev_pt ha hb hc'.wk _
  ipra_rw [s, reindex_eq totBody (a * (b * c)) ha, cM_mul ha, tot_blocks hb c]

alias comm_alg := LeanProofs.IPRA.DiophantineNumberTheory.GaussProduct.shuffle

/-- `#{m < a b c : gcd(m, b) = 1} = a c φ(b)`. -/
theorem coprime_count {b : PTm n} (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (a c : PTm n) :
    Γ ⊢[PRAAx] Tot (a * (b * c)) b ≐ (a * c) * phi b := by
  ipra_rw [comm_alg a b c]; exact tot_blocks hb (a * c)

theorem ind_alg {J N A B a b c ph : PTm n} (hJ : Γ ⊢[PRAAx] J ≐ c * ph) (hN : Γ ⊢[PRAAx] N ≐ a * (b * c))
    (hA : Γ ⊢[PRAAx] A ≐ b * c) (hB : Γ ⊢[PRAAx] B ≐ (a * c) * ph) : Γ ⊢[PRAAx] J * N ≐ A * B := by
  ipra_lc 𝔞 N * natEq hJ + 𝔞 c * 𝔞 ph * natEq hN - 𝔞 B * natEq hA - 𝔞 b * 𝔞 c * natEq hB

/-- **Independence**: in the sample `m < N = a b c`, with `#A = #{a ∣ m}`, `#B = #{gcd(m, b) = 1}`,
`#(A ∩ B) · N = #A · #B`. -/
theorem independence {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hc : Γ ⊢[PRAAx] gcd a b ≐ one) (c : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF evB) (a * (b * c)) (pairT a b) * (a * (b * c)) ≐
      cM (a * (b * c)) a * Tot (a * (b * c)) b :=
  ind_alg (joint_count ha hb hc c) (.eqRefl _) (cM_mul ha (b * c)) (coprime_count hb a c)

end LeanProofs.IPRA.AnalyticNumberTheory.FiniteIndependence
