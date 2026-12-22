import IPRADerivations.Foundations.CrtCoprime
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LcmUpto

/-!
# Least common multiples of finite families

Infrastructure for `diophantine-number-theory/number_theory_ipra_2026-11-22`, `chapters/elementary.tex`, `el:crt`
(the Chinese remainder theorem for a finite system of moduli, with representative below
`L = lcm(m_0, …, m_{k−1})`).

The formula `lcm(A, B) = ⌊AB / gcd(A, B)⌋` of `TotientCorollaries` also works at zero.

* `lcm_factors` identifies the modulus in `ChineseRemainder.crt_unique_all`.
* `lcm_cong_all` combines congruences, `lcm_dvd_of_all` proves leastness and
  `lcm_mono_all` gives monotonicity for divisibility.
* `gcd_lcm_distrib` proves the distributive identity by cancelling coprime factors.
* for a family of moduli `m_i = mB(i, y) + 1` (as in `CrtCoprime`): `Lc K y = lcm(m_0, …, m_{K−1})` by primitive
  recursion, `Lc_succ`, `Lc_pos`, **`m_dvd_Lc`** (`m_i ∣ Lc K` for `i < K`), **`Lc_cong`** (`x ≡ z (mod m_i)` for
  every `i < K` gives `x ≡ z (mod Lc K)`; the hypothesis is the universally quantified formula).
-/

namespace LeanProofs.IPRA.Foundations.CrtLcm

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (lcm_pos)
open LeanProofs.IPRA.Foundations.CrtCoprime (mS mS_at m_pos)

local notation "lcm" => AnalyticNumberTheory.TotientCorollaries.lcm

variable {n : ℕ} {Γ : List (Fm PTm n)}

alias mul_one_r := Common.mul_one_right

/-! ## Two moduli -/

/-- Both factorizations use the same gcd. When it vanishes, both inputs vanish. -/
theorem lcm_factors (A B : PTm n) :
    Γ ⊢[PRAAx] (lcm A B ≐ A * quo B (gcd A B)) ⋏ (lcm A B ≐ B * quo A (gcd A B)) := by
  refine .orE (zero_or_succ (gcd A B)) ?_ ?_
  · have hz : ((gcd A B ≐ zero) :: Γ) ⊢[PRAAx] lcm A B ≐ zero :=
      (congrAp2 quoF (mul_eq_zero_of_left (gcd_eq_zero Prf.hyp0)) (.eqRefl _)).eqTrans (quo_zero _)
    exact .andI (hz.eqTrans (mul_eq_zero_of_left (gcd_eq_zero Prf.hyp0)).eqSymm)
      (hz.eqTrans (mul_eq_zero_of_left (Gcd.eq_zero_right Prf.hyp0)).eqSymm)
  · have d := Gcd.gcd_dvd_all (Γ := Γ) A B
    exact .andI
      (Division.quo_eq_mul Prf.hyp0 ((congrMul (.eqRefl A) (factor_of_dvd d.andE₂.wk)).eqTrans (by ipra_ring)))
      (Division.quo_eq_mul Prf.hyp0 ((congrMul (factor_of_dvd d.andE₁.wk) (.eqRefl B)).eqTrans (by ipra_ring)))

/-- Congruences combine at the least common multiple even if a modulus is zero. -/
theorem lcm_cong_all {A B x z : PTm n} (h1 : Γ ⊢[PRAAx] rem x A ≐ rem z A)
    (h2 : Γ ⊢[PRAAx] rem x B ≐ rem z B) : Γ ⊢[PRAAx] rem x (lcm A B) ≐ rem z (lcm A B) :=
  rem_congr_of_dvd (dvd_congr (lcm_factors A B).andE₁ (dvd_refl _)) (ChineseRemainder.crt_unique_all h1 h2)

theorem lcm_dvd_of_all {A B z : PTm n} (h1 : Γ ⊢[PRAAx] dvd A z) (h2 : Γ ⊢[PRAAx] dvd B z) :
    Γ ⊢[PRAAx] dvd (lcm A B) z :=
  (lcm_cong_all (h1.eqTrans (rem_zero A).eqSymm) (h2.eqTrans (rem_zero B).eqSymm)).eqTrans (rem_zero _)

theorem lcm_mono_all {d e c : PTm n} (h : Γ ⊢[PRAAx] dvd d e) : Γ ⊢[PRAAx] dvd (lcm d c) (lcm e c) :=
  let factors := lcm_factors (Γ := Γ) e c
  lcm_dvd_of_all (dvd_trans_all h (dvd_of_multiple factors.andE₁)) (dvd_of_multiple factors.andE₂)

theorem lcm_crt {A B : PTm n} (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) (hB : Γ ⊢[PRAAx] B ≐ succ (pred B)) :
    Γ ⊢[PRAAx] lcm A B ≐ A * quo B (gcd A B) :=
  let _ := hA
  let _ := hB
  (lcm_factors A B).andE₁

theorem lcm_cong {A B x z : PTm n} (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) (hB : Γ ⊢[PRAAx] B ≐ succ (pred B))
    (h1 : Γ ⊢[PRAAx] rem x A ≐ rem z A) (h2 : Γ ⊢[PRAAx] rem x B ≐ rem z B) :
    Γ ⊢[PRAAx] rem x (lcm A B) ≐ rem z (lcm A B) :=
  let _ := hA
  let _ := hB
  lcm_cong_all h1 h2

theorem lcm_dvd_of {A B z : PTm n} (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) (hB : Γ ⊢[PRAAx] B ≐ succ (pred B))
    (h1 : Γ ⊢[PRAAx] dvd A z) (h2 : Γ ⊢[PRAAx] dvd B z) : Γ ⊢[PRAAx] dvd (lcm A B) z :=
  let _ := hA
  let _ := hB
  lcm_dvd_of_all h1 h2

theorem dvd_lcm_left {A B : PTm n} (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) (hB : Γ ⊢[PRAAx] B ≐ succ (pred B)) :
    Γ ⊢[PRAAx] dvd A (lcm A B) := dvd_of_multiple (lcm_crt hA hB)

theorem dvd_lcm_right {A B : PTm n} (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) (hB : Γ ⊢[PRAAx] B ≐ succ (pred B)) :
    Γ ⊢[PRAAx] dvd B (lcm A B) :=
  let _ := hA
  let _ := hB
  dvd_of_multiple (lcm_factors A B).andE₂

/-- `d ∣ e` gives `lcm(d, c) ∣ lcm(e, c)`. -/
theorem lcm_mono {d e c : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (he : Γ ⊢[PRAAx] e ≐ succ (pred e))
    (hc : Γ ⊢[PRAAx] c ≐ succ (pred c)) (h : Γ ⊢[PRAAx] dvd d e) : Γ ⊢[PRAAx] dvd (lcm d c) (lcm e c) :=
  let _ := hd
  let _ := he
  let _ := hc
  lcm_mono_all h

/-! ## Distributivity -/

/-- The gcd distributes over the lcm, including zero inputs.
Write `D` and `E` for the left and right sides. Each reduced cofactor `t`
satisfies `D ∣ E t`. The two cofactors are coprime when the gcd is positive. -/
theorem gcd_lcm_distrib (A B C : PTm n) :
    Γ ⊢[PRAAx] gcd (lcm A B) C ≐ lcm (gcd A C) (gcd B C) := by
  have ab := lcm_factors (Γ := Γ) A B
  have inner := lcm_factors (Γ := Γ) (gcd A C) (gcd B C)
  have parts := Gcd.gcd_dvd_all (Γ := Γ) (lcm A B) C
  refine dvd_antisymm ?_ (lcm_dvd_of_all
    (Gcd.gcd_dvd_gcd (dvd_of_multiple ab.andE₁) (dvd_refl C))
    (Gcd.gcd_dvd_gcd (dvd_of_multiple ab.andE₂) (dvd_refl C)))
  have scale {X t : PTm n} (e : Γ ⊢[PRAAx] lcm A B ≐ X * t)
      (h : Γ ⊢[PRAAx] dvd (gcd X C) (lcm (gcd A C) (gcd B C))) :
      Γ ⊢[PRAAx] dvd (gcd (lcm A B) C) (lcm (gcd A C) (gcd B C) * t) := by
    refine dvd_trans_all ?_ (dvd_mul_pair h (dvd_refl t))
    exact dvd_congr (mul_comm t _) (Gcd.dvd_mul_gcd
      (dvd_congr (e.eqTrans (mul_comm _ _)) parts.andE₁)
      (dvd_congr (mul_comm _ _) (dvd_mul_all t parts.andE₂)))
  refine .orE (zero_or_succ (gcd A B)) ?_ (Gcd.dvd_of_coprime_pair
    (scale ab.andE₂ (dvd_of_multiple inner.andE₂)).wk
    (scale ab.andE₁ (dvd_of_multiple inner.andE₁)).wk (Gcd.coprime_quotients Prf.hyp0))
  exact dvd_trans_all parts.andE₂.wk (dvd_congr_left
    ((Gcd.congrGcd (gcd_eq_zero Prf.hyp0) (.eqRefl C)).eqTrans (Gcd.gcd_zero_left C))
    (dvd_of_multiple inner.andE₁.wk))

theorem le_max_right (a b : PTm n) : Γ ⊢[PRAAx] le b (a + monus b a) :=
  Common.le_add_monus b a

/-- `v_p(gcd(lcm(A, B), C)) ≤ v_p(lcm(gcd(A, C), gcd(B, C)))` for a prime `p`. -/
theorem dist_val {p A B C : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] A ≐ succ (pred A))
    (hB : Γ ⊢[PRAAx] B ≐ succ (pred B)) (hC : Γ ⊢[PRAAx] C ≐ succ (pred C)) :
    Γ ⊢[PRAAx] le (val p (gcd (lcm A B) C)) (val p (lcm (gcd A C) (gcd B C))) :=
  let _ := hp
  let _ := hA
  let _ := hB
  let _ := hC
  le_congr (.eqRefl _) (val_congr p (gcd_lcm_distrib A B C)) (le_refl _)

/-- **`gcd(lcm(A, B), C) ∣ lcm(gcd(A, C), gcd(B, C))`** for `A, B, C ≥ 1`. -/
theorem dist_dvd {A B C : PTm n} (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) (hB : Γ ⊢[PRAAx] B ≐ succ (pred B))
    (hC : Γ ⊢[PRAAx] C ≐ succ (pred C)) :
    Γ ⊢[PRAAx] dvd (gcd (lcm A B) C) (lcm (gcd A C) (gcd B C)) :=
  let _ := hA
  let _ := hB
  let _ := hC
  dvd_congr (gcd_lcm_distrib A B C) (dvd_refl _)

/-! ## The lcm of a family -/

section Family

variable (mB : PTm 2)

/-- The step `lcm(prev, m_K)`, over `0 = K`, `1 = prev`, `2 = y`. -/
def stepB : PTm 3 := lcm (var 1) (Syn.subst ![var 0, var 2] (mS mB))

/-- `Lc K y = lcm(m_0, …, m_{K−1})`, `Lc 0 y = 1`. -/
abbrev Lc (K y : PTm n) : PTm n := ap2 (rec2 (succ zero) (stepB mB)) K y

theorem Lc_zero (y : PTm n) : Γ ⊢[PRAAx] Lc mB zero y ≐ one := by
  have h := rec2_zero (Γ := Γ) (succ zero) (stepB mB) y
  simp only [ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at h
  exact h

theorem sub02 (σ : Fin 3 → PTm n) :
    Syn.subst σ (Syn.subst ![var 0, var 2] mB) = inst2 mB (σ 0) (σ 2) := by
  simp [subst_reindex2]

theorem Lc_succ (K y : PTm n) : Γ ⊢[PRAAx] Lc mB (succ K) y ≐ lcm (Lc mB K y) (inst2 (mS mB) K y) := by
  have h := rec2_succ (Γ := Γ) (succ zero) (stepB mB) K y
  have e : Syn.subst ![K, ap2 (rec2 (succ zero) (stepB mB)) K y, y] (stepB mB) =
      lcm (Lc mB K y) (inst2 (mS mB) K y) := by
    rw [mS_at]
    ipra_ind_simp [stepB, AnalyticNumberTheory.TotientCorollaries.lcm, Lc, mS, subst_ap2, subst_ex2,
      sub02, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [e] at h; exact h

theorem Lc_pos (K y : PTm n) : Γ ⊢[PRAAx] Lc mB K y ≐ succ (pred (Lc mB K y)) := by
  ipra_qfind_at K with (Lc mB (var 0) (Syn.shift y) ≐ succ (pred (Lc mB (var 0) (Syn.shift y))))
    [Lc, subst_ap2]
  · exact Common.pos_of_succ (Lc_zero mB y)
  · exact Common.pos_of_succ ((Lc_succ mB _ _).eqTrans (lcm_pos Prf.hyp0 (m_pos mB _ _)))

theorem Lc_step_dvd (K y : PTm n) : Γ ⊢[PRAAx] dvd (Lc mB K y) (Lc mB (succ K) y) :=
  dvd_congr (Lc_succ mB K y).eqSymm (dvd_of_multiple (lcm_factors _ _).andE₁)

/-- **`m_i ∣ Lc K` for `i < K`.** -/
theorem m_dvd_Lc {i K y : PTm n} (hi : Γ ⊢[PRAAx] lt i K) : Γ ⊢[PRAAx] dvd (inst2 (mS mB) i y) (Lc mB K y) := by
  have hit : Γ ⊢[PRAAx] lt i K ⟶ dvd (inst2 (mS mB) i y) (Lc mB K y) := by
    ipra_qfind_at K with (lt (Syn.shift i) (var 0) ⟶
      dvd (inst2 (mS mB) (Syn.shift i) (Syn.shift y)) (Lc mB (var 0) (Syn.shift y)))
      (⟨le_QF _ _, trivial⟩) [Lc, dvd, subst_lt, subst_ap2, subst_inst2]
    · exact .impI (lt_zero_absurd _ Prf.hyp0)
    · refine .impI (.orE (lt_succ_cases Prf.hyp0) ?_ ?_)
      · exact dvd_trans_all (.impE hyp2 Prf.hyp0) (Lc_step_dvd mB _ _)
      · exact dvd_congr (Lc_succ mB _ _).eqSymm (dvd_congr_left
          (congrInst2 (mS mB) Prf.hyp0.eqSymm (.eqRefl _))
          (dvd_of_multiple (lcm_factors _ _).andE₂))
  exact .impE hit hi

/-- **Congruence modulo every `m_i`, `i < K`, gives congruence modulo `Lc K`.** -/
theorem Lc_cong {x z K y : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      (rem (Syn.shift x) (inst2 (mS mB) (var 0) (Syn.shift y)) ≐
        rem (Syn.shift z) (inst2 (mS mB) (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] rem x (Lc mB K y) ≐ rem z (Lc mB K y) := by
  ipra_qfind_upto K with
    (rem (Syn.shift x) (Lc mB (var 0) (Syn.shift y)) ≐ rem (Syn.shift z) (Lc mB (var 0) (Syn.shift y)))
    [Lc, rem, subst_ap2]
  · have e := Lc_zero (Γ := Γ) mB y
    exact (congrAp2 remF (.eqRefl _) e).eqTrans ((AnalyticNumberTheory.Euler.rem_one _).eqTrans
      ((AnalyticNumberTheory.Euler.rem_one _).eqSymm.eqTrans (congrAp2 remF (.eqRefl _) e.eqSymm)))
  · exact (congrAp2 remF (.eqRefl _) (Lc_succ mB _ _)).eqTrans
      ((lcm_cong_all Prf.hyp1 h.atBoundedStep).eqTrans (congrAp2 remF (.eqRefl _) (Lc_succ mB _ _).eqSymm))

end Family

end LeanProofs.IPRA.Foundations.CrtLcm
