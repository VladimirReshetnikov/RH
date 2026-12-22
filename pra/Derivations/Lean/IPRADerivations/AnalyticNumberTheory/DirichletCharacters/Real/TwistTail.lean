import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.MeanZeroBridge
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.TwistVector

/-!
# Truncation errors for the principal twist

Evaluating the twisted vector at the principal character gives a
series with terms `w(n) · twist(n)`. Cancel the common prefix of the
truncations at `N ≤ M`. The remaining `M − N` terms start at `N + 1`
and cost at most `⌊d/2⌋ · φ(Q) · w(N+1)` by `twist_tail_count`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open AbsDiff (absd)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- One term of the series tail is one term of the window at `s = N + 1`: given the principal summand
`tabMassB (twWB W κ) (N + i) = W((N + i) + 1, y) · χ((N + i) + 1)` (`hs`) and the reduction modulo `d Q` (`hr`),
`offB (tabMassB (twWB W κ)) i = χ(((N + 1) + i) mod dQ) · W((N + 1) + i, y)`. -/
theorem ttl_ser_tail_pt (W κ χ : PTm 2) (i N Q y d : PTm k)
    (hs : Γ ⊢[PRAAx] inst2 (tabMassB (twWB W κ)) (N + i) (pairT Q (pairT y (pairT d d))) ≐
      inst2 W (succ (N + i)) y * inst2 χ (succ (N + i)) (quadTwistPar d Q))
    (hr : Γ ⊢[PRAAx] inst2 χ (rem (succ (N + i)) (d * Q)) (quadTwistPar d Q) ≐
      inst2 χ (succ (N + i)) (quadTwistPar d Q)) :
    Γ ⊢[PRAAx] inst2 (offB (tabMassB (twWB W κ))) i (pairT N (pairT Q (pairT y (pairT d d)))) ≐
      inst2 (tailB χ W) i (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) y)) :=
  (offB_at (tabMassB (twWB W κ)) i N (pairT Q (pairT y (pairT d d)))).eqTrans
    (hs.eqTrans ((congrMul (.eqRefl _) hr.eqSymm).eqTrans
      (tailB_at_succ χ W i N (d * Q) (quadTwistPar d Q) y).eqSymm))

/-- The series tail `Σ_{i<R} tabMassB (twWB W κ) (N + i)` is the window sum at `s = N + 1`. -/
theorem ttl_ser_tail_sum (W κ χ : PTm 2) {d Q : PTm k} (hd : Γ ⊢[PRAAx] le (succ zero) d)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (hs : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (n y' d' Q' : PTm m), (Δ ⊢[PRAAx] le (succ zero) Q') →
      (Δ ⊢[PRAAx] inst2 (tabMassB (twWB W κ)) n (pairT Q' (pairT y' (pairT d' d'))) ≐
        inst2 W (succ n) y' * inst2 χ (succ n) (quadTwistPar d' Q')))
    (hr : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (c d' Q' : PTm m), (Δ ⊢[PRAAx] le (succ zero) d') →
      (Δ ⊢[PRAAx] le (succ zero) Q') →
      (Δ ⊢[PRAAx] inst2 χ (rem c (d' * Q')) (quadTwistPar d' Q') ≐ inst2 χ c (quadTwistPar d' Q')))
    (R N y : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (offB (tabMassB (twWB W κ)))) R (pairT N (pairT Q (pairT y (pairT d d)))) ≐
      ap2 (sumF (tailB χ W)) R (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) y)) := by
  refine sum_congr_bounded _ _ _ _ R ?_
  ipra_enter [_hi] with [hd, hQ] using [mzb_sh_par, rcc_shift_mul, shift_pairT, shift_succ'', subst_le]
  exact ttl_ser_tail_pt W κ χ (var 0) (Syn.shift N) (Syn.shift Q) (Syn.shift y) (Syn.shift d)
    (hs (Syn.shift N + var 0) (Syn.shift y) (Syn.shift d) (Syn.shift Q) hQ)
    (hr (succ (Syn.shift N + var 0)) (Syn.shift d) (Syn.shift Q) hd hQ)

private theorem ttl_twist_tail_le_count {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b N R : PTm k) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (offB (tabMassB (twWB rwG quadP)))) R
          (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))))
        (ap2 (sumF (offB (tabMassB (twWB rwG quadM)))) R
          (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))))))
      (half d * Totient.phi Q * rootWeight K a b (succ N)) := by
  let y := pairT K (pairT a b)
  have hd : Γ ⊢[PRAAx] le (succ zero) d := rcc_prime_one_le hp
  have cP := ttl_ser_tail_sum (Γ := Γ) rwG quadP quadTwistP hd hQ (fun n y' d' Q' h => tw_series_twistP rwG n y' d' h)
    (fun c d' Q' h1 h2 => ttl_twistP_rem h1 h2 c) R N y
  have cM := ttl_ser_tail_sum (Γ := Γ) rwG quadM quadTwistM hd hQ (fun n y' d' Q' h => tw_series_twistM rwG n y' d' h)
    (fun c d' Q' h1 h2 => ttl_twistM_rem h1 h2 c) R N y
  exact le_congr (cps_absd_congr cP cM).eqSymm (.eqRefl _) (twist_tail_count hp hodd hQ hc K a b (succ N) R)

/-- The original tail estimate. -/
theorem ttl_twist_tail_le {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b N R : PTm k) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (offB (tabMassB (twWB rwG quadP)))) R
          (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))))
        (ap2 (sumF (offB (tabMassB (twWB rwG quadM)))) R
          (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))))))
      (two * (d * Q) * rootWeight K a b (succ N)) :=
  le_trans (ttl_twist_tail_le_count hp hodd hQ hc K a b N R) (mul_le_mul_right _ (twist_count_le_budget d Q))

/-- The absolute difference of two twisted series truncations in crossed form. -/
theorem twist_series_cauchy_count {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b : PTm k) {N M : PTm k}
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tabMassB (twWB rwG quadP))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
          ap2 (sumF (tabMassB (twWB rwG quadM))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))))
        (ap2 (sumF (tabMassB (twWB rwG quadM))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
          ap2 (sumF (tabMassB (twWB rwG quadP))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))))
      (half d * Totient.phi Q * rootWeight K a b (succ N)) := by
  let y := pairT Q (pairT (pairT K (pairT a b)) (pairT d d))
  let R := monus M N
  have split (χ : PTm 2) := (congrAp2 (sumF (tabMassB (twWB rwG χ))) (eq_add_of_le hNM) (.eqRefl y)).eqTrans
    (sum_split (tabMassB (twWB rwG χ)) N R y)
  exact le_congr (cps_absd_cut (split quadP) (split quadM)).eqSymm (.eqRefl _)
    (ttl_twist_tail_le_count hp hodd hQ hc K a b N R)

/-- The original Cauchy estimate for the series. -/
theorem twist_series_cauchy {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b : PTm k) {N M : PTm k}
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tabMassB (twWB rwG quadP))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
          ap2 (sumF (tabMassB (twWB rwG quadM))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))))
        (ap2 (sumF (tabMassB (twWB rwG quadM))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
          ap2 (sumF (tabMassB (twWB rwG quadP))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))))
      (two * (d * Q) * rootWeight K a b (succ N)) :=
  le_trans (twist_series_cauchy_count hp hodd hQ hc K a b hNM) (mul_le_mul_right _ (twist_count_le_budget d Q))

/-- The period count also controls the table evaluated at the principal character. -/
theorem twist_eval_cauchy_count {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b : PTm k) {N M : PTm k}
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q +
          evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q)
        (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q +
          evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q))
      (half d * Totient.phi Q * rootWeight K a b (succ N)) := by
  let y := pairT K (pairT a b)
  exact le_congr (cps_absd_congr
    (congrAdd (tw_eval_principal_pos rwG (N := M) (y := y) (d := d) hQ)
      (tw_eval_principal_neg rwG (N := N) (y := y) (d := d) hQ))
    (congrAdd (tw_eval_principal_neg rwG (N := M) (y := y) (d := d) hQ)
      (tw_eval_principal_pos rwG (N := N) (y := y) (d := d) hQ))).eqSymm (.eqRefl _)
    (twist_series_cauchy_count hp hodd hQ hc K a b hNM)

/-- The original Cauchy estimate for the evaluated table. -/
theorem twist_eval_cauchy {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b : PTm k) {N M : PTm k}
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q +
          evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q)
        (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q +
          evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q))
      (two * (d * Q) * rootWeight K a b (succ N)) :=
  le_trans (twist_eval_cauchy_count hp hodd hQ hc K a b hNM) (mul_le_mul_right _ (twist_count_le_budget d Q))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
