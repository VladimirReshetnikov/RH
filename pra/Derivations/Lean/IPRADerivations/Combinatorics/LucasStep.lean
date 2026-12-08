import IPRADerivations.Combinatorics.Vandermonde
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.Multiplicative
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Lucas's congruence, one digit at a time

Packet: `diophantine-number-theory/number_theory_ipra_2026-11-22`, `chapters/elementary.tex`, `el:lucas`:

  "Let `p` be prime and write `n = ∑ n_i p^i` and `k = ∑ k_i p^i` with digits in `[0, p)` … Then
  `C(n, k) ≡ ∏_i C(n_i, k_i) (mod p)`, where a binomial coefficient with lower index exceeding the upper is zero."

This module derives the step that removes the last digit: for a prime `p` and all `N`, `K`,

    C(N, K) ≡ C(⌊N/p⌋, ⌊K/p⌋) · C(N mod p, K mod p)   (mod p)                         (**`lucas_step`**),

with the guarded coefficient `gb` of `Combinatorics/Vandermonde` (zero when the lower index exceeds the upper).

The proof is not the coefficient comparison of the packet. It is an induction on `N` by Pascal's rule
`C(N + 1, K + 1) = C(N, K + 1) + C(N, K)`: with `T(N, K) = C(⌊N/p⌋, ⌊K/p⌋) C(N mod p, K mod p)`,

    T(N + 1, K + 1) ≡ T(N, K + 1) + T(N, K)   (mod p)                                   (`T_step`)

by the four cases "carry / no carry" of the two successors (`dig_no`, `dig_carry`, from the recursion equations
`rem_succ`, `quo_succ` of `Core/Division`). Three cases are Pascal's rule or a vanishing coefficient; in the case
where only `N` carries the right side is `C(n, k) C(p, b + 1)` with `1 ≤ b + 1 ≤ p − 1`, which is divisible by `p`
(`Fermat.prime_dvd_binom`). The induction formula is the vanishing of the count of violations over `K < R`.
-/

namespace LeanProofs.IPRA.Combinatorics.LucasStep

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.Stirling (gle_of_le)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb congrGb gb_zero gb_self gb_above gb_pascal)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP prime_of_isP isP_of_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (prime_dvd_binom prime_shift)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eq_of_viol viol_of_eq)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' pos_of_eq_mul eq_of_dvd' one_le_of_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.BoundedReflection (eqb_cases eq_of_eqb one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The digits of a successor -/

alias mul_one_r := Common.mul_one_right
theorem add_one_r (X : PTm n) : Γ ⊢[PRAAx] X + one ≐ succ X := by ipra_ring

/-- No carry: when `(z mod K) + 1 ≠ K`, the quotient is unchanged and the remainder increases by one. -/
theorem dig_no {z K : PTm n} (h : Γ ⊢[PRAAx] eqb (succ (rem z K)) K ≐ zero) :
    Γ ⊢[PRAAx] (quo (succ z) K ≐ quo z K) ⋏ (rem (succ z) K ≐ succ (rem z K)) :=
  Division.div_mod_succ_no_carry h

/-- Carry: when `(z mod K) + 1 = K`, the quotient increases by one and the remainder is zero. -/
theorem dig_carry {z K : PTm n} (h : Γ ⊢[PRAAx] eqb (succ (rem z K)) K ≐ one) :
    Γ ⊢[PRAAx] (quo (succ z) K ≐ succ (quo z K)) ⋏ (rem (succ z) K ≐ zero) :=
  Division.div_mod_succ_carry h

/-- `x < p` and `x + 1 ≠ p` give `x + 1 < p`. -/
theorem lt_succ_of_ne {x p : PTm n} (hx : Γ ⊢[PRAAx] lt x p) (h : Γ ⊢[PRAAx] eqb (succ x) p ≐ zero) :
    Γ ⊢[PRAAx] lt (succ x) p := by
  ipra_cases (lt_or_eq_of_le (hx : Γ ⊢[PRAAx] le (succ x) p)) as heq with [h]
  · exact heq
  · exact .botE _ (one_ne_zero _ ((eqb_of_eq heq).eqSymm.eqTrans h))

/-- `x + 1 < p = y + 1` gives `x + 1 ≤ y`. -/
theorem le_of_lt_succ {x y p : PTm n} (h : Γ ⊢[PRAAx] lt (succ x) p) (e : Γ ⊢[PRAAx] succ y ≐ p) :
    Γ ⊢[PRAAx] le (succ x) y := by
  ipra_le! with [h, e]

/-! ## The digit product -/

/-- `T(N, K) = C(⌊N/p⌋, ⌊K/p⌋) · C(N mod p, K mod p)`. -/
abbrev T (p N K : PTm n) : PTm n := gb (quo N p) (quo K p) * gb (rem N p) (rem K p)

theorem congrT {p p' N N' K K' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p') (hN : Γ ⊢[PRAAx] N ≐ N')
    (hK : Γ ⊢[PRAAx] K ≐ K') : Γ ⊢[PRAAx] T p N K ≐ T p' N' K' :=
  congrMul (congrGb (congrAp2 quoF hN hp) (congrAp2 quoF hK hp))
    (congrGb (congrAp2 remF hN hp) (congrAp2 remF hK hp))

theorem T_zero_K (p N : PTm n) : Γ ⊢[PRAAx] T p N zero ≐ one :=
  (congrMul ((congrGb (.eqRefl _) (quo_zero p)).eqTrans (gb_zero _))
    ((congrGb (.eqRefl _) (rem_zero p)).eqTrans (gb_zero _))).eqTrans (one_mul one)

/-- `C(0, K) = T(0, K)`: both are `[K = 0]`. -/
theorem T_zero_N {p : PTm n} (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (K : PTm n) :
    Γ ⊢[PRAAx] gb zero K ≐ T p zero K := by
  dsimp only [T]
  ipra_cases (zero_or_succ K) as hK with [hp]
  · ipra_rw! [hK, quo_zero p, rem_zero p, gb_zero zero]
  · refine (gb_above (one_le_of_pos hK)).eqTrans ?_
    ipra_cases (zero_or_succ (rem K p)) as hr with [hp, hK]
    · ipra_rw! [quo_zero p, gb_above (one_le_of_pos (pos_of_eq_mul hK (eq_of_dvd' hp hr)))]
    · ipra_rw! [rem_zero p, gb_above (one_le_of_pos hr)]

/-! ## The four cases of the step -/

theorem dist_alg {X P A B : PTm n} (h : Γ ⊢[PRAAx] P ≐ A + B) : Γ ⊢[PRAAx] X * P ≐ X * A + X * B := by
  ipra_alg with [h]

theorem alg01 {X Y u v w : PTm n} (hu : Γ ⊢[PRAAx] u ≐ one) (hv : Γ ⊢[PRAAx] v ≐ one)
    (hw : Γ ⊢[PRAAx] w ≐ zero) : Γ ⊢[PRAAx] X * u ≐ X * v + Y * w := by
  ipra_alg with [hu, hv, hw]

theorem alg11 {P A B u v w : PTm n} (hP : Γ ⊢[PRAAx] P ≐ A + B) (hu : Γ ⊢[PRAAx] u ≐ one)
    (hv : Γ ⊢[PRAAx] v ≐ one) (hw : Γ ⊢[PRAAx] w ≐ one) : Γ ⊢[PRAAx] P * u ≐ A * v + B * w := by
  ipra_alg with [hP, hu, hv, hw]

/-- Only `N` carries: both sides vanish modulo `p`. -/
theorem case10 {p X Y a b : PTm n} (hp : Γ ⊢[PRAAx] prime p) (ea : Γ ⊢[PRAAx] succ a ≐ p)
    (hb : Γ ⊢[PRAAx] lt (succ b) p) :
    Γ ⊢[PRAAx] rem (Y * gb zero (succ b)) p ≐ rem (X * gb a (succ b) + X * gb a b) p := by
  have ppos := prime_eq_succ_pred hp
  have eg : Γ ⊢[PRAAx] gb p (succ b) ≐ binom p (succ b) :=
    (congrMul (gle_of_le (by ipra_le! with [hb])) (.eqRefl _)).eqTrans (one_mul _)
  have d1 : Γ ⊢[PRAAx] dvd p (X * gb p (succ b)) :=
    dvd_congr ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) eg.eqSymm))
      (dvd_mul' ppos X (prime_dvd_binom hp ea.eqSymm (le_of_lt_succ hb ea)))
  ipra_rw [gb_above ((succ_monus_succ _ _).eqTrans (zero_le b)), mul_zero Y, rem_zero p,
    (dist_alg (gb_pascal a b)).eqSymm, ea, d1]

/-- **The step of the digit product**: `T(N + 1, K + 1) ≡ T(N, K + 1) + T(N, K) (mod p)`. -/
theorem T_step {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (N K : PTm n) :
    Γ ⊢[PRAAx] rem (T p (succ N) (succ K)) p ≐ rem (T p N (succ K) + T p N K) p := by
  have ppos := prime_eq_succ_pred hp
  have ha : Γ ⊢[PRAAx] lt (rem N p) p := rem_lt' ppos N
  have hb : Γ ⊢[PRAAx] lt (rem K p) p := rem_lt' ppos K
  dsimp only [T]
  ipra_cases (eqb_cases (succ (rem N p)) p) as cN with [ha, hp, hb]
  · ipra_obtain ⟨qN, rN⟩ := dig_no cN
    ipra_cases (eqb_cases (succ (rem K p)) p) as cK with [cN, qN, rN, ha]
    · ipra_obtain ⟨qK, rK⟩ := dig_no cK
      ipra_rw [qN, rN, qK, rK]
      exact congrAp2 remF (dist_alg (gb_pascal _ _)) (.eqRefl _)
    · ipra_obtain ⟨qK, rK⟩ := dig_carry cK
      ipra_rw [qN, rN, qK, rK]
      exact congrAp2 remF (alg01 (gb_zero _) (gb_zero _) (gb_above (le_of_lt_succ (lt_succ_of_ne ha cN) (eq_of_eqb cK)))) (.eqRefl _)
  · ipra_obtain ⟨qN, rN⟩ := dig_carry cN
    have ea := eq_of_eqb cN
    ipra_cases (eqb_cases (succ (rem K p)) p) as cK with [hp, hb, qN, rN, ea]
    · ipra_obtain ⟨qK, rK⟩ := dig_no cK
      ipra_rw [qN, rN, qK, rK]
      exact case10 hp ea (lt_succ_of_ne hb cK)
    · ipra_obtain ⟨qK, rK⟩ := dig_carry cK
      have eab : ((eqb (succ (rem K p)) p ≐ one) :: (eqb (succ (rem N p)) p ≐ one) :: Γ) ⊢[PRAAx] rem K p ≐ rem N p := by
        ipra_alg with [ea, eq_of_eqb cK]
      ipra_rw [qN, rN, qK, rK, eab]
      exact congrAp2 remF (alg11 (gb_pascal _ _) (gb_zero _) (gb_zero _) (gb_self _)) (.eqRefl _)

/-! ## The induction on `N` -/

/-- `1 ∸ [C(N, K) mod p = T(N, K) mod p]`, over `0 = K`, `1 = ⟨p, N⟩`. -/
abbrev violB : PTm 2 :=
  monus one (eqb (rem (gb (sndT (var 1)) (var 0)) (fstT (var 1)))
    (rem (T (fstT (var 1)) (sndT (var 1)) (var 0)) (fstT (var 1))))

theorem inst2_viol (K y : PTm n) :
    inst2 violB K y =
      monus one (eqb (rem (gb (sndT y) K) (fstT y)) (rem (T (fstT y) (sndT y) K) (fstT y))) := by
  simp [inst2]

theorem viol_at (K p N : PTm n) :
    Γ ⊢[PRAAx] inst2 violB K (pairT p N) ≐ monus one (eqb (rem (gb N K) p) (rem (T p N K) p)) := by
  rw [inst2_viol]
  ipra_congr! with [fst_pair p N, snd_pair p N]

theorem eq_at {p N s R : PTm n} (ih : Γ ⊢[PRAAx] ap2 (sumF violB) R (pairT p N) ≐ zero)
    (hs : Γ ⊢[PRAAx] lt s R) : Γ ⊢[PRAAx] rem (gb N s) p ≐ rem (T p N s) p :=
  eq_of_viol ((viol_at s p N).eqSymm.eqTrans (sum_zero_elim violB ih hs))

theorem viol_point {p N r R : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ih : Γ ⊢[PRAAx] ap2 (sumF violB) R (pairT p N) ≐ zero) (hr : Γ ⊢[PRAAx] lt r R) :
    Γ ⊢[PRAAx] inst2 violB r (pairT p (succ N)) ≐ zero := by
  have ppos := prime_eq_succ_pred hp
  refine (viol_at r p (succ N)).eqTrans (viol_of_eq ?_)
  ipra_cases (zero_or_succ r) as e with [hp, ppos, ih, hr]
  · ipra_rw [e, gb_zero _, T_zero_K p (succ N)]
  · have l₁ := lt_congr e (.eqRefl _) hr
    have s2 := rem_add_congr ppos (eq_at ih l₁) (eq_at ih (le_trans (le_succ_self _) l₁))
    ipra_rw [e, gb_pascal N (pred r), s2, (T_step hp N (pred r)).eqSymm]

theorem viol_step {p N R : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ih : Γ ⊢[PRAAx] ap2 (sumF violB) R (pairT p N) ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF violB) R (pairT p (succ N)) ≐ zero := by
  ipra_sum_zero [hr] with [ih] using [Syn.shift]
  exact viol_point (prime_shift hp).wk ih hr

theorem viol_base {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (R : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF violB) R (pairT p zero) ≐ zero := by
  ipra_sum_zero [_hr] using [Syn.shift]
  exact (viol_at _ _ _).eqTrans (viol_of_eq (congrAp2 remF (T_zero_N (prime_eq_succ_pred (prime_shift hp)).wk _) (.eqRefl _)))

/-- Variables: `0 = N` (induction), `1 = p`, `2 = R`. -/
abbrev lucasF : Fm PTm 3 :=
  (isP (var 1) ≐ one) ⟶ (ap2 (sumF violB) (var 2) (pairT (var 1) (var 0)) ≐ zero)

theorem lucas_open : ([] : List (Fm PTm 3)) ⊢[PRAAx] lucasF := by
  dsimp only [lucasF]
  ipra_induct (var 0 : PTm 3) (⟨trivial, trivial⟩)
  · exact .impI (viol_base (prime_of_isP Prf.hyp0) _)
  · simp [Fm.shift]
    exact .impI (viol_step (prime_of_isP Prf.hyp0) (.impE Prf.hyp1 Prf.hyp0))

/-- **Lucas's congruence, last digit**: for a prime `p`,
`C(N, K) ≡ C(⌊N/p⌋, ⌊K/p⌋) · C(N mod p, K mod p) (mod p)`. -/
theorem lucas_step {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (N K : PTm n) :
    Γ ⊢[PRAAx] rem (gb N K) p ≐ rem (gb (quo N p) (quo K p) * gb (rem N p) (rem K p)) p := by
  have i := inst (Γ := Γ) lucas_open (![N, p, succ K] : Fin 3 → PTm n)
  simp [lucasF] at i
  exact eq_at (.impE i (isP_of_prime hp)) ((succ_monus_succ _ _).eqTrans (le_refl _))

end LeanProofs.IPRA.Combinatorics.LucasStep
