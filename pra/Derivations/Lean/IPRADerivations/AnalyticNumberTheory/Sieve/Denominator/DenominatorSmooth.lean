import IPRADerivations.AnalyticNumberTheory.Sieve.Denominator.DenominatorModulus

/-!
# The left endpoint of the denominator bound: `H_q(z) ≤ S_{A_q(z)}(z)`

Packet: `analytic-number-theory/prime_distribution_ipra`, `paper/sections/05_sieve.tex`, the proof of
`eq:sieve-denominator`: every `n ≤ z` coprime to `q` is a product of primes `p ≤ z` with `p ∤ q`.

With `A_q(y) = ∏_{p ≤ y, gcd(p, q) = 1} p` (`DenominatorModulus.Aq`):

* `prime_dvd_Aq`: a prime `p ≤ y` with `gcd(p, q) = 1` divides `A_q(y)`;
* `Aq_dvd_mono`: `A_q(y) ∣ A_q(y')` for `y ≤ y'`;
* `sm_core`, `sm_step`, **`smooth_coprime`**: `m ≥ 1` and `gcd(m, q) = 1` give `m ∣ A_q(m)^m`, by strong
  induction through the least prime factor (as `Smooth.smooth_self`, with the coprimality carried as a bit of
  the violation);
* **`dvd_Aq_pow`**: for `1 ≤ m ≤ z` coprime to `q`, `m ∣ A_q(z)^z`;
* `sum_le2`: comparison of two bounded sums with different parameters;
* **`Hq_le`**: `H_q(z) = ∑_{1 ≤ m ≤ z} [gcd(m, q) = 1] ⌊F/m⌋ ≤ ∑_{1 ≤ m ≤ z} [m ∣ A_q(z)^z] ⌊F/m⌋`.

With `DenominatorModulus.smooth_le_totient` (at `L = z`, `F = z!`) this gives
`H_q(z) ≤ ∑_{d ≤ z} [d ∣ A_q(z)] ⌊z!/φ(d)⌋` (**`Hq_le_G`**).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.DenominatorSmooth

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (dvd_of_le_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two congrSg congrEqb')
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm (PE)
open LeanProofs.IPRA.AnalyticNumberTheory.Smooth (pw_dvd_base_exp prod_prefix_dvd K_eq lpf_two K_split cof_pos cof_lt factor_zero_step)
open LeanProofs.IPRA.AnalyticNumberTheory.SieveSurvivors (sz_alg)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerDomination (Sm gB par g_at term term_pos le_zero_of)
open LeanProofs.IPRA.AnalyticNumberTheory.TotientSumStep (Gs)
open LeanProofs.IPRA.AnalyticNumberTheory.DenominatorModulus (Aq Aq_pos Aq_succ val_Aq_at_prime smooth_le_totient)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Divisibility in the modulus -/

/-- A prime `p ≤ y` with `gcd(p, q) = 1` divides `A_q(y)`. -/
theorem prime_dvd_Aq {p y q : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] gcd p q ≐ one)
    (hpy : Γ ⊢[PRAAx] le p y) : Γ ⊢[PRAAx] dvd p (Aq y q) :=
  let v := (val_Aq_at_prime hp y q).eqTrans
    ((congrMul (eqb_of_eq hc) ((congrSg (monus_of_eq (sz_alg (eq_add_of_le hpy)))).eqTrans (sg_succ _))).eqTrans
      (one_mul _))
  (congrAp2 remF (.eqRefl _) (pw_one p).eqSymm).eqTrans
    (dvd_of_le_val (m := Aq y q) (t := one) (prime_two hp) (le_congr (.eqRefl _) v.eqSymm (le_refl one)))

theorem Aq_dvd_step {y d q : PTm n} (ih : Γ ⊢[PRAAx] dvd (Aq y q) (Aq (y + d) q)) :
    Γ ⊢[PRAAx] dvd (Aq y q) (Aq (y + succ d) q) :=
  dvd_congr ((Aq_succ (y + d) q).eqSymm.eqTrans
    (congrAp2 (prodF (PE totBody)) (congrSucc (add_succ y d).eqSymm) (.eqRefl _)))
    (dvd_mul' (Aq_pos y q) _ ih)

/-- `A_q(y) ∣ A_q(y')` for `y ≤ y'`. -/
theorem Aq_dvd_mono {y y' : PTm n} (q : PTm n) (h : Γ ⊢[PRAAx] le y y') :
    Γ ⊢[PRAAx] dvd (Aq y q) (Aq y' q) :=
  prod_prefix_dvd (PE totBody) q (Aq_pos y q) (Order.succ_le_succ h)

/-- Variables: `0 = d`, `1 = y`, `2 = q`. -/
abbrev monoF : Fm PTm 3 :=
  dvd (ap2 (prodF (PE totBody)) (succ (var 1)) (var 2)) (ap2 (prodF (PE totBody)) (succ (var 1 + var 0)) (var 2))

theorem mono_open : ([] : List (Fm PTm 3)) ⊢[PRAAx] monoF :=
  Aq_dvd_mono (var 2) (le_add_right (var 1) (var 0))

/-! ## Peeling the least prime factor -/

/-- `K ≥ 2`, `gcd(K, q) = 1`, and the cofactor `m = K/ℓ(K)` with `m ∣ A_q(m)^m`, give `K ∣ A_q(K)^K`. -/
theorem sm_core {K q : PTm n} (hK : Γ ⊢[PRAAx] le two K) (hc : Γ ⊢[PRAAx] gcd K q ≐ one)
    (hm : Γ ⊢[PRAAx] dvd (quo K (lpf K)) (pw (Aq (quo K (lpf K)) q) (quo K (lpf K)))) :
    Γ ⊢[PRAAx] dvd K (pw (Aq K q) K) :=
  let split := lpf_two hK
  let hpPos := prime_eq_succ_pred split.andE₁
  Smooth.dvd_pow_of_lpf_and_cofactor hK (Aq_pos _ _) (Aq_pos _ _)
    (prime_dvd_Aq split.andE₁ (coprime_dvd_left hpPos split.andE₂ hc) (dvd_le' hpPos split.andE₂ (eq_succ_pred (K_eq hK))))
    hm (Aq_dvd_mono q (le_of_lt (cof_lt hK)))

/-- Eliminate a coprime summand by whether its indicator vanishes or both tests pass. -/
theorem coprime_term_orE {m q X : PTm n} {φ : Fm PTm n}
    (off : ((sg m * (eqb (gcd m q) one * X) ≐ zero) :: Γ) ⊢[PRAAx] φ)
    (on : ((gcd m q ≐ one) :: (m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] φ) : Γ ⊢[PRAAx] φ :=
  let hz := Prf.impI off
  .orE (zero_or_succ m)
    (.impE hz.wk (mul_eq_zero_of_left ((congrSg Prf.hyp0).eqTrans sg_zero)))
    (.orE (eq_or_ne (gcd m q) one) on
      (.impE hz.wk.wk (mul_eq_zero_of_right (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)))))

/-- Read a coprime summand when its positive-index and coprimality tests both pass. -/
theorem coprime_term_value {m q : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hc : Γ ⊢[PRAAx] gcd m q ≐ one) (X : PTm n) : Γ ⊢[PRAAx] sg m * (eqb (gcd m q) one * X) ≐ X :=
  (congrMul ((congrSg hm).eqTrans (sg_succ _)) (congrMul (eqb_of_eq hc) (.eqRefl _))).eqTrans
    ((one_mul _).eqTrans (one_mul _))

/-! ## The strong induction -/

/-- The violation `[m ≥ 1][gcd(m, q) = 1][m ∤ A_q(m)^m]`, over `0 = m`, `1 = q`. -/
abbrev vB : PTm 2 :=
  sg (var 0) * (eqb (gcd (var 0) (var 1)) one *
    sg (rem (pw (ap2 (prodF (PE totBody)) (succ (var 0)) (var 1)) (var 0)) (var 0)))

theorem inst2_v (m q : PTm n) :
    inst2 vB m q = sg m * (eqb (gcd m q) one * sg (rem (pw (Aq m q) m) m)) := by
  ipra_ind_simp [inst2, subst_eqb, subst_ex2, subst_ap2, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem bits_alg {s b X : PTm n} (hs : Γ ⊢[PRAAx] s ≐ one) (hb : Γ ⊢[PRAAx] b ≐ one)
    (h : Γ ⊢[PRAAx] s * (b * X) ≐ zero) : Γ ⊢[PRAAx] X ≐ zero :=
  DenominatorRange.one_mul_zero hb (DenominatorRange.one_mul_zero hs h)

theorem of_viol {m q : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hc : Γ ⊢[PRAAx] gcd m q ≐ one)
    (h : Γ ⊢[PRAAx] sg m * (eqb (gcd m q) one * sg (rem (pw (Aq m q) m) m)) ≐ zero) :
    Γ ⊢[PRAAx] dvd m (pw (Aq m q) m) :=
  sg_zero_inv (bits_alg ((congrSg hm).eqTrans (sg_succ _)) (eqb_of_eq hc) h)

theorem viol_of {m q : PTm n} (h : Γ ⊢[PRAAx] dvd m (pw (Aq m q) m)) :
    Γ ⊢[PRAAx] sg m * (eqb (gcd m q) one * sg (rem (pw (Aq m q) m) m)) ≐ zero :=
  mul_eq_zero_of_right (mul_eq_zero_of_right ((congrSg h).eqTrans sg_zero))

theorem two_alg {K P Q : PTm n} (h1 : Γ ⊢[PRAAx] K ≐ succ P) (h2 : Γ ⊢[PRAAx] P ≐ succ Q) :
    Γ ⊢[PRAAx] K ≐ two + Q := by ipra_lc natEq h1 + natEq h2

theorem sm_step {K q : PTm n} (ih : Γ ⊢[PRAAx] ap2 (sumF vB) K q ≐ zero) :
    Γ ⊢[PRAAx] sg K * (eqb (gcd K q) one * sg (rem (pw (Aq K q) K) K)) ≐ zero := by
  rw [← inst2_v]
  refine factor_zero_step vB ih (by rw [inst2_v]; exact mul_eq_zero_of_left sg_zero)
    (by rw [inst2_v]; exact viol_of (dvd_of_eq' Common.one_pos (w := pw (Aq one q) one) (one_mul _).eqSymm))
    fun {_} hK z => ?_
  rw [inst2_v] at z ⊢
  refine .orE (eq_or_ne (gcd K q) one) ?_ (mul_eq_zero_of_right (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)))
  have mpos := cof_pos (hK.wk (ψ := gcd K q ≐ one))
  exact viol_of (sm_core hK.wk Prf.hyp0
    (of_viol mpos (coprime_dvd_left mpos (dvd_of_eq' mpos ((K_split hK.wk).eqTrans (mul_comm _ _))) Prf.hyp0) z.wk))

/-- **Every `m ≥ 1` coprime to `q` divides `A_q(m)^m`**. -/
theorem smooth_coprime {m q : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hc : Γ ⊢[PRAAx] gcd m q ≐ one) :
    Γ ⊢[PRAAx] dvd m (pw (Aq m q) m) :=
  of_viol hm hc (by simpa only [inst2_v] using strong_ind (Γ := Γ) vB (fun _ _ hS => by rw [inst2_v]; exact sm_step hS) m q)

/-- **For `1 ≤ m ≤ z` coprime to `q`, `m ∣ A_q(z)^z`**. -/
theorem dvd_Aq_pow {m z q : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hc : Γ ⊢[PRAAx] gcd m q ≐ one)
    (hmz : Γ ⊢[PRAAx] le m z) : Γ ⊢[PRAAx] dvd m (pw (Aq z q) z) :=
  dvd_trans' hm (pw_pos' (Aq_pos _ _) _) (smooth_coprime hm hc)
    (pw_dvd_base_exp (Aq_pos _ _) (Aq_pos _ _) (Aq_dvd_mono q hmz) hmz)

/-! ## The comparison of the sums -/

/-- Comparison of two bounded sums with different parameters. -/
alias sum_le2 := LeanProofs.IPRA.sum_le_params

/-- `[m ≥ 1][gcd(m, q) = 1] ⌊F/m⌋`, over `0 = m`, `1 = ⟨q, F⟩`. -/
abbrev hqB : PTm 2 := sg (var 0) * (eqb (gcd (var 0) (fstT (var 1))) one * quo (sndT (var 1)) (var 0))

theorem inst2_hq (m y : PTm n) :
    inst2 hqB m y = sg m * (eqb (gcd m (fstT y)) one * quo (sndT y) m) := by
  ipra_ind_simp [inst2, subst_eqb, subst_ex2, subst_ap2, subst_fstT, subst_sndT, Matrix.cons_val_zero,
    Matrix.cons_val_one]

theorem hq_at (m q F : PTm n) :
    Γ ⊢[PRAAx] inst2 hqB m (pairT q F) ≐ sg m * (eqb (gcd m q) one * quo F m) := by
  rw [inst2_hq]; exact congrMul (.eqRefl _) (congrMul
    (congrEqb' (LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl _) (fst_pair q F))
      (.eqRefl _)) (congrAp2 quoF (snd_pair q F) (.eqRefl _)))

/-- `H_q(N) = ∑_{m < N} [m ≥ 1][gcd(m, q) = 1] ⌊F/m⌋`. -/
abbrev Hq (q F N : PTm n) : PTm n := ap2 (sumF hqB) N (pairT q F)

/-- The term of `H_q` at `m ≤ z` is at most the term of the smooth sum for `A_q(z)^z`. -/
theorem hq_le_term {m z q F : PTm n} (hmz : Γ ⊢[PRAAx] le m z) :
    Γ ⊢[PRAAx] le (sg m * (eqb (gcd m q) one * quo F m)) (term (Aq z q) z F m) :=
  coprime_term_orE (m := m) (q := q) (X := quo F m) (le_zero_of Prf.hyp0)
    (le_congr (coprime_term_value Prf.hyp1 Prf.hyp0 _).eqSymm
      (term_pos Prf.hyp1 (dvd_Aq_pow Prf.hyp1 Prf.hyp0 hmz.wk.wk)).eqSymm (le_refl _))

/-- **`H_q(z) ≤ S_{A_q(z)}(z)`** with the exponent `L = z`. -/
theorem Hq_le (q F z : PTm n) : Γ ⊢[PRAAx] le (Hq q F (succ z)) (Sm (Aq z q) z F (succ z)) := by
  refine sum_le2 hqB gB (pairT q F) (EulerDomination.par (Aq z q) z F) (succ z) (.allI (.impI ?_))
  have hlt : (lt (var 0) (Syn.shift (succ z)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (succ (Syn.shift z)) := by
    simpa [Syn.shift] using Prf.hyp0
  simpa [Syn.shift] using le_congr (hq_at _ _ _).eqSymm (g_at _ _ _ _).eqSymm (hq_le_term (Order.le_of_lt_succ hlt))

/-- **`H_q(z) ≤ ∑_{d ≤ z} [d ∣ A_q(z)] ⌊z!/φ(d)⌋`**. -/
theorem Hq_le_G (q z : PTm n) : Γ ⊢[PRAAx] le (Hq q (fact z) (succ z)) (Gs (Aq z q) z (succ z)) :=
  le_trans (Hq_le q (fact z) z) (smooth_le_totient z q z (le_refl z))

end LeanProofs.IPRA.AnalyticNumberTheory.DenominatorSmooth
