import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.WeightedCharacterWindows
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.RealCharClosure
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtProductSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticOrthogonality
import IPRADerivations.Analysis.Exponential.RationalPowers.RootWeight

/-!
# Quadratic character windows

For an odd prime `p`, each sign occurs `⌊p/2⌋` times in one period.
By Abel summation this same count, multiplied by the first weight,
bounds any weighted window with nonincreasing natural weights.
A twist by the principal character modulo `Q` multiplies both counts
by `φ(Q)` when `Q` is positive and coprime to `p`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open AbsDiff (absd)

section Quadratic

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

end Quadratic

/-! ## Twisting by a principal character -/

variable {k : Nat} {Γ : List (Fm PTm k)}

theorem mzb_sh_par (d Q : PTm k) :
    Syn.shift (quadTwistPar d Q) = quadTwistPar (Syn.shift d) (Syn.shift Q) := by
  simp only [quadTwistPar, shift_pairT]

theorem mzb_sh_sum (F : PTm 2) (a b : PTm k) :
    Syn.shift (ap2 (sumF F) a b) = ap2 (sumF F) (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, subst_ap2]

/-- The lifted principal negative part vanishes. -/
theorem mzb_prinM_lift (c Q : PTm k) : Γ ⊢[PRAAx] inst2 (liftB prinM) c (pairT Q Q) ≐ zero :=
  rcc_prinM_lift c Q

/-- `twistP(c) = quadP(c mod d, d) · prinP(c mod Q, Q)`. -/
theorem mzb_twistP_at (c d Q : PTm k) :
    Γ ⊢[PRAAx] inst2 quadTwistP c (quadTwistPar d Q) ≐ inst2 quadP (rem c d) d * inst2 prinP (rem c Q) Q :=
  rcc_twist_readP c d Q

/-- `twistM(c) = quadM(c mod d, d) · prinP(c mod Q, Q)`. -/
theorem mzb_twistM_at (c d Q : PTm k) :
    Γ ⊢[PRAAx] inst2 quadTwistM c (quadTwistPar d Q) ≐ inst2 quadM (rem c d) d * inst2 prinP (rem c Q) Q :=
  rcc_twist_readM c d Q

private theorem twist_sum_of (T F : PTm 2) {d Q : PTm k}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (read : ∀ {j : Nat} {Δ : List (Fm PTm j)} (c d Q : PTm j),
      Δ ⊢[PRAAx] inst2 T c (quadTwistPar d Q) ≐ inst2 F (rem c d) d * inst2 prinP (rem c Q) Q) :
    Γ ⊢[PRAAx] ap2 (sumF T) (d * Q) (quadTwistPar d Q) ≐ ap2 (sumF F) d d * ap2 (sumF prinP) Q Q := by
  have cop := DiophantineNumberTheory.Coprime.gcd_comm_one hd hc
  refine (sum_congr_bounded T (CrtProductSum.productBody F prinP) (quadTwistPar d Q)
    (pairT (pairT d Q) (pairT d Q)) (d * Q) ?_).eqTrans
      (CrtProductSum.sum_product F prinP d Q d Q hd hQ cop)
  ipra_enter [_inside] using [quadTwistPar]
  exact (read (var 0) (Syn.shift d) (Syn.shift Q)).eqTrans
    (CrtProductSum.product_body_at F prinP _ _ _ _ _).eqSymm

/-- Positive part of the CRT product formula. `Σ_{c<dQ} twistP(c) = (Σ_{b<d} quadP(b, d)) · Σ_{g<Q} prinP(g, Q)`. -/
theorem twist_sumP {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF quadTwistP) (d * Q) (quadTwistPar d Q) ≐
      ap2 (sumF quadP) d d * ap2 (sumF prinP) Q Q :=
  twist_sum_of quadTwistP quadP (prime_eq_succ_pred hp) (Common.pos_of_one_le hQ) hc mzb_twistP_at

/-- Negative part of the CRT product formula. `Σ_{c<dQ} twistM(c) = (Σ_{b<d} quadM(b, d)) · Σ_{g<Q} prinP(g, Q)`. -/
theorem twist_sumM {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF quadTwistM) (d * Q) (quadTwistPar d Q) ≐
      ap2 (sumF quadM) d d * ap2 (sumF prinP) Q Q :=
  twist_sum_of quadTwistM quadM (prime_eq_succ_pred hp) (Common.pos_of_one_le hQ) hc mzb_twistM_at

/-- Both factorizations over a complete period. -/
theorem twist_sum {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] (ap2 (sumF quadTwistP) (d * Q) (quadTwistPar d Q) ≐
        ap2 (sumF quadP) d d * ap2 (sumF prinP) Q Q) ⋏
      (ap2 (sumF quadTwistM) (d * Q) (quadTwistPar d Q) ≐
        ap2 (sumF quadM) d d * ap2 (sumF prinP) Q Q) :=
  .andI (twist_sumP hp hQ hc) (twist_sumM hp hQ hc)

/-- Twisting by the principal character preserves the vanishing period sum. -/
theorem twist_mean {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF quadTwistP) (d * Q) (quadTwistPar d Q) ≐
      ap2 (sumF quadTwistM) (d * Q) (quadTwistPar d Q) :=
  (twist_sumP hp hQ hc).eqTrans
    ((congrMul (quad_orth hp hodd) (.eqRefl _)).eqTrans (twist_sumM hp hQ hc).eqSymm)

/-- Each sign occurs `⌊d/2⌋ · φ(Q)` times in the product period. -/
theorem twist_period_count {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF quadTwistM) (d * Q) (quadTwistPar d Q) ≐ half d * Totient.phi Q :=
  (twist_sumM hp hQ hc).eqTrans (congrMul (quad_orth_neg hp hodd) (.eqRefl _))

/-- The two sign counts together fit into a period, even without coprimality hypotheses. -/
theorem twist_period_mass (d Q : PTm k) : Γ ⊢[PRAAx] le (two * (half d * Totient.phi Q)) (d * Q) :=
  le_congr (mul_assoc _ _ _) (.eqRefl _) (Common.mul_le_mul (le_of_eq_add (half_par d)) (Totient.phi_le_self Q))

/-- Compare with the original estimate for a period of length `dQ`. -/
theorem twist_count_le_budget (d Q : PTm k) : Γ ⊢[PRAAx] le (half d * Totient.phi Q) (two * (d * Q)) :=
  le_congr (.eqRefl _) (mul_assoc two d Q) (Common.mul_le_mul (quad_count_le_budget d) (Totient.phi_le_self Q))

/-- The first weight times the count bounds every weighted window of the twist. -/
theorem twist_weighted_window_count (G : PTm 2) {d Q z : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (s R : PTm k) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tailB quadTwistP G)) R (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s z)))
        (ap2 (sumF (tailB quadTwistM G)) R (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s z))))
      (half d * Totient.phi Q * inst2 G s z) :=
  le_congr (.eqRefl _) (congrMul (twist_period_count hp hodd hQ hc) (.eqRefl _))
    (window_tail_count quadTwistP quadTwistM G (Common.pos_mul (prime_eq_succ_pred hp) (Common.pos_of_one_le hQ))
      (twist_mean hp hodd hQ hc) hG s R)

/-! ## Dyadic weights on the twisted row -/

/-- `twistP(c mod dQ) = twistP(c)` for `d, Q ≥ 1`. -/
theorem ttl_twistP_rem {d Q : PTm k} (hd : Γ ⊢[PRAAx] le (succ zero) d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (c : PTm k) :
    Γ ⊢[PRAAx] inst2 quadTwistP (rem c (d * Q)) (quadTwistPar d Q) ≐ inst2 quadTwistP c (quadTwistPar d Q) := by
  ipra_rw [mzb_twistP_at (rem c (d * Q)) d Q, mzb_twistP_at c d Q,
    rcc_rem_rem hd hQ (.eqRefl (d * Q)) c, rcc_rem_rem hQ hd (mul_comm d Q) c]

/-- `twistM(c mod dQ) = twistM(c)` for `d, Q ≥ 1`. -/
theorem ttl_twistM_rem {d Q : PTm k} (hd : Γ ⊢[PRAAx] le (succ zero) d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (c : PTm k) :
    Γ ⊢[PRAAx] inst2 quadTwistM (rem c (d * Q)) (quadTwistPar d Q) ≐ inst2 quadTwistM c (quadTwistPar d Q) := by
  ipra_rw [mzb_twistM_at (rem c (d * Q)) d Q, mzb_twistM_at c d Q,
    rcc_rem_rem hd hQ (.eqRefl (d * Q)) c, rcc_rem_rem hQ hd (mul_comm d Q) c]

/-- The summand of the twisted window: `twist((s + i) mod dQ) · ⌊2^k (s + i)^(−a/b)⌋`. -/
theorem twist_tail_at (χ : PTm 2) (i s d Q K a b : PTm k) :
    Γ ⊢[PRAAx] inst2 (tailB χ rwG) i
        (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b)))) ≐
      inst2 χ (rem (s + i) (d * Q)) (quadTwistPar d Q) * rootWeight K a b (s + i) :=
  (tailB_at χ rwG i s (d * Q) (quadTwistPar d Q) (pairT K (pairT a b))).eqTrans
    (congrMul (.eqRefl _) (rwG_at K a b (s + i)))

/-- The positive summand without the reduction: `twistP(s + i) · ⌊2^k (s + i)^(−a/b)⌋` (`d, Q ≥ 1`). -/
theorem twist_tail_atP {d Q : PTm k} (hd : Γ ⊢[PRAAx] le (succ zero) d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (i s K a b : PTm k) :
    Γ ⊢[PRAAx] inst2 (tailB quadTwistP rwG) i
        (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b)))) ≐
      inst2 quadTwistP (s + i) (quadTwistPar d Q) * rootWeight K a b (s + i) :=
  (twist_tail_at quadTwistP i s d Q K a b).eqTrans (congrMul (ttl_twistP_rem hd hQ (s + i)) (.eqRefl _))

/-- The negative summand without the reduction: `twistM(s + i) · ⌊2^k (s + i)^(−a/b)⌋` (`d, Q ≥ 1`). -/
theorem twist_tail_atM {d Q : PTm k} (hd : Γ ⊢[PRAAx] le (succ zero) d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (i s K a b : PTm k) :
    Γ ⊢[PRAAx] inst2 (tailB quadTwistM rwG) i
        (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b)))) ≐
      inst2 quadTwistM (s + i) (quadTwistPar d Q) * rootWeight K a b (s + i) :=
  (twist_tail_at quadTwistM i s d Q K a b).eqTrans (congrMul (ttl_twistM_rem hd hQ (s + i)) (.eqRefl _))

/-- The dyadic twist bound, including the empty window. -/
theorem twist_tail_count {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b s R : PTm k) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tailB quadTwistP rwG)) R
          (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b)))))
        (ap2 (sumF (tailB quadTwistM rwG)) R
          (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b))))))
      (half d * Totient.phi Q * rootWeight K a b s) :=
  le_congr (.eqRefl _) (congrMul (.eqRefl _) (rwG_at K a b s))
    (twist_weighted_window_count rwG hp hodd hQ hc (rwG_anti (pairT K (pairT a b))) s R)

/-- The original bound for the inclusive range `0 ≤ i ≤ L`. -/
theorem twist_tail {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b s L : PTm k) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tailB quadTwistP rwG)) (succ L)
          (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b)))))
        (ap2 (sumF (tailB quadTwistM rwG)) (succ L)
          (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b))))))
      (two * (d * Q) * rootWeight K a b s) :=
  le_trans (twist_tail_count hp hodd hQ hc K a b s (succ L)) (mul_le_mul_right _ (twist_count_le_budget d Q))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
