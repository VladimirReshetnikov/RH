import IPRADerivations.Combinatorics.KummerDigits
import IPRADerivations.Combinatorics.BinomialTheorem
import IPRADerivations.Algebra.TwistedFrobeniusDeterminantContradiction
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderCertificates

/-!
# Artin–Hasse / Dwork Splitting-Function Valuation Slopes and Tag-Saving Bounds

Lightweight embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports)
of the arithmetic backbone of Dwork's splitting function and the multi-prime product-formula
tag-saving contradiction (OpenAI ERH preprint, Dec 11, 2026, `main.tex` Section 2.6 lines 1136–1193
and Section 13.4 lines 5267–5303):

1. **Section 1 — Legendre Factorial Bounds and Artin–Hasse Slope `1/(p - 1)`**:
   - `pred_mul_val_fact_add_ds`, `pred_mul_val_fact_le`, `ds_pos_of_pos`,
     `pred_mul_val_fact_lt_of_pos`.
   - `geomSum` (`∑_{i < j} p^i`), `geomSum_zero`, `geomSum_succ`,
     `pred_mul_geomSum_add_one`, `self_le_geomSum`,
     `artin_hasse_exp_lower`, `artin_hasse_factor_nonneg`.

2. **Section 2 — Dwork Splitting Valuation Slope `d_p = (p - 1)/p^2` for `j ≥ 2`**:
   - Exact cleared equality at `j = 2` (`dwork_geom_base_two`), exact step increment
     `p^2 ((2p - 1) p^k - 1)` (`dwork_geom_step_exact`), and `j ≥ 2` induction (`dwork_geom_lower`).
   - Cleared factor valuation `p^2 (p - 1) (r j + v_p(r!)) + r p^j (p - 1)^2 ≤ p^2 r p^j`
     (`dwork_factor_cleared_valuation`).
   - Congruence-error factor valuation `p (p - 1) v_p(r!) + r (p - 1)^2 ≤ r p^2`
     (`dwork_congruence_factor_valuation`).
   - Cauchy product/degree additivity (`dwork_slope_add`).

3. **Section 3 — Tag-Count Truncated Addition, Stepanov–Binomial Bound, and Dwork Contradiction**:
   - `tagCombine`, `tagCombine_le_cap`, `tagCombine_comm`, `tagCombine_assoc`,
     `tagCombine_mono`, `tagCombine_full_left`, `tagCombine_full_right`.
   - `binom_symm`, `fact_mul_binom_le_pow`, `two_pow_le_two_mul_fact`,
     `succ_pow_le_three_mul_pow`, `self_pow_le_three_pow_mul_fact`,
     `pow_mul_binom_le_three_mul_pow`, `stepanov_binomial_degree_fraction`
     (`2^{k R} ≤ binom ℓ k` for `1 ≤ k ≤ ℓ` implies `k · 2^R ≤ 3 ℓ`).
   - `dworkPrimeExpBody`, `dwork_det_zero_of_prime_excess`,
     `dwork_contradiction_of_nonzero_det` via `TwistedFrobeniusDeterminantContradiction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.DividedPowers.DworkSplittingValuation

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden bden_pos fact_one_eq)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq binom_zero' binom_self')
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (tBody inst2_t binomial_at)
open LeanProofs.IPRA.Combinatorics.KummerDigits (ds legendre_sum)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dB dB_at)
open LeanProofs.IPRA.Algebra.TwistedFrobeniusDeterminantContradiction
  (primeBlogWeightBody det_zero_of_blog_divisibility_gt_arch contradiction_of_nonzero_det_and_prime_excess)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_pw_local {k m : ℕ} (σ : Fin k → PTm m) (b e : PTm k) :
    Syn.subst σ (pw b e) = pw (Syn.subst σ b) (Syn.subst σ e) := by
  simp only [pw, subst_ap2]

private theorem congrPw {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pw a b ≐ pw a' b' :=
  congrAp2 powF hb ha

private theorem congrFact {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] fact a ≐ fact a' :=
  congrAp2 factF h (.eqRefl zero)

private theorem fact_succ_eq (y : PTm n) : Γ ⊢[PRAAx] fact (succ y) ≐ fact y * succ y :=
  fact_succ y zero

private theorem congrBinom' {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] binom a b ≐ binom a' b' :=
  Combinatorics.BinomialTheorem.congrBinom ha hb

private theorem shift_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift a) (Syn.shift b) := by
  simpa only [le, Fm.shift, Syn.shift, Fm.subst_eq, PTm.subst_monus,
    ConciseIPRA.PTm.subst_zero] using Prf.shift h

private theorem shift_le_one {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift a) := by
  simpa only [le, Fm.shift, Syn.shift, one, Fm.subst_eq, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.shift h

private theorem shift_le_two {a : PTm n} (h : Γ ⊢[PRAAx] le two a) :
    Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift a) := by
  simpa only [le, Fm.shift, Syn.shift, two, one, Fm.subst_eq, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.shift h

private theorem mul_pw (a b k : PTm n) :
    Γ ⊢[PRAAx] pw (a * b) k ≐ pw a k * pw b k := by
  let P : Fm PTm (n + 1) :=
    pw (Syn.shift a * Syn.shift b) (var 0) ≐ pw (Syn.shift a) (var 0) * pw (Syn.shift b) (var 0)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    refine qfIndUpTo k trivial ?_ ?_
    · simp only [P, Fm.subst_eq, PTm.subst_mul, subst_pw_local,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact (pw_zero (a * b)).eqTrans ((congrMul (pw_zero a) (pw_zero b)).eqTrans (one_mul one)).eqSymm
    · simp only [P, Fm.subst_eq, PTm.subst_mul, subst_pw_local,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift k) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] pw (Syn.shift a * Syn.shift b) (var 0) ≐
          pw (Syn.shift a) (var 0) * pw (Syn.shift b) (var 0) := Prf.hyp1
      exact (pw_succ (Syn.shift a * Syn.shift b) (var 0)).eqTrans
        ((congrMul ih (.eqRefl _)).eqTrans
          ((by ipra_ring : Δ ⊢[PRAAx] _ ≐
              (pw (Syn.shift a) (var 0) * Syn.shift a) * (pw (Syn.shift b) (var 0) * Syn.shift b)).eqTrans
            (congrMul (pw_succ _ _).eqSymm (pw_succ _ _).eqSymm)))
  simpa only [P, Fm.subst_eq, PTm.subst_mul, subst_pw_local,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

private theorem pw_mono_base {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) (k : PTm n) :
    Γ ⊢[PRAAx] le (pw a k) (pw b k) := by
  let P : Fm PTm (n + 1) := le (pw (Syn.shift a) (var 0)) (pw (Syn.shift b) (var 0))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    refine qfIndUpTo k trivial ?_ ?_
    · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr (pw_zero a).eqSymm (pw_zero b).eqSymm (le_refl one)
    · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift k) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] le (pw (Syn.shift a) (var 0)) (pw (Syn.shift b) (var 0)) := Prf.hyp1
      have hsh : Δ ⊢[PRAAx] le (Syn.shift a) (Syn.shift b) := (shift_le h).wk.wk
      have hmul : Δ ⊢[PRAAx] le (pw (Syn.shift a) (var 0) * Syn.shift a) (pw (Syn.shift b) (var 0) * Syn.shift b) :=
        by ipra_le 𝔞 (pw (Syn.shift a) (var 0)) * sl hsh + 𝔞 (Syn.shift b) * sl ih
      exact le_congr (pw_succ (Syn.shift a) (var 0)).eqSymm (pw_succ (Syn.shift b) (var 0)).eqSymm hmul
  simpa only [P, le, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

private theorem pw_inj_le {a b k : PTm n} (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] le (pw a k) (pw b k)) : Γ ⊢[PRAAx] le a b := by
  refine .orE (le_total a b) Prf.hyp0 ?_
  refine .orE (lt_or_eq_of_le (Prf.hyp0 : (le b a :: Γ) ⊢[PRAAx] le b a)) ?_ ?_
  · let Δ : List (Fm PTm n) := lt b a :: le b a :: Γ
    have hlt : Δ ⊢[PRAAx] lt b a := Prf.hyp0
    have hkpos : Δ ⊢[PRAAx] k ≐ succ (pred k) := Common.pos_of_one_le (hk.wk.wk : Δ ⊢[PRAAx] le one k)
    have hb_lt : Δ ⊢[PRAAx] le (succ b) a := hlt
    refine .orE (zero_or_succ b) ?_ ?_
    · let Δ0 : List (Fm PTm n) := (b ≐ zero) :: Δ
      have hb0 : Δ0 ⊢[PRAAx] b ≐ zero := Prf.hyp0
      have hpw0 : Δ0 ⊢[PRAAx] pw b k ≐ zero :=
        ((congrPw hb0 hkpos.wk).eqTrans (pw_succ zero (pred k))).eqTrans (mul_zero _)
      have ha1 : Δ0 ⊢[PRAAx] le one a :=
        le_congr (congrSucc hb0) (.eqRefl a) hb_lt.wk
      have h1_le_pw : Δ0 ⊢[PRAAx] le one (pw a k) := pw_one_le ha1 k
      have h10 : Δ0 ⊢[PRAAx] le one zero := le_trans h1_le_pw (le_congr (.eqRefl _) hpw0 h.wk.wk.wk)
      exact .botE _ (lt_zero_absurd Fm.bot h10)
    · let Δs : List (Fm PTm n) := (b ≐ succ (pred b)) :: Δ
      have h1_le_b : Δs ⊢[PRAAx] le one b := Common.one_le_of_pos (Prf.hyp0 : Δs ⊢[PRAAx] b ≐ succ (pred b))
      have hp_pos : Δs ⊢[PRAAx] le one (pw b (pred k)) := pw_one_le h1_le_b (pred k)
      have h1 : Δs ⊢[PRAAx] le (pw b (pred k) * succ b) (pw (succ b) (pred k) * succ b) :=
        mul_le_mul_right (succ b) (pw_mono_base (le_succ_self b) (pred k))
      have hlt_b : Δs ⊢[PRAAx] lt (pw b (pred k) * b) (pw b (pred k) * succ b) := by
        ipra_le sl hp_pos
      have hstep : Δs ⊢[PRAAx] lt (pw b k) (pw (succ b) k) :=
        lt_congr ((congrAp2 powF hkpos.wk (.eqRefl b)).eqTrans (pw_succ b (pred k))).eqSymm
          ((congrAp2 powF hkpos.wk (.eqRefl (succ b))).eqTrans (pw_succ (succ b) (pred k))).eqSymm
          (lt_of_lt_of_le hlt_b h1)
      have hle_a : Δs ⊢[PRAAx] le (pw (succ b) k) (pw a k) := pw_mono_base hb_lt.wk k
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le (lt_of_lt_of_le hstep hle_a) h.wk.wk.wk))
  · let Δe : List (Fm PTm n) := (b ≐ a) :: le b a :: Γ
    exact le_congr (Prf.hyp0 : Δe ⊢[PRAAx] b ≐ a) (.eqRefl b) (le_refl b)

private theorem lt_pw_of_two_le {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) (r : PTm n) :
    Γ ⊢[PRAAx] lt r (pw p r) := by
  let P : Fm PTm (n + 1) := lt (var 0) (pw (Syn.shift p) (var 0))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst r) := by
    refine qfIndUpTo r trivial ?_ ?_
    · simp only [P, lt, le, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr (.eqRefl one) (pw_zero p).eqSymm (le_refl one)
    · simp only [P, lt, le, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift r) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] lt (var 0) (pw (Syn.shift p) (var 0)) := Prf.hyp1
      have hp2 : Δ ⊢[PRAAx] le two (Syn.shift p) := (shift_le_two hp).wk.wk
      have h1 : Δ ⊢[PRAAx] le one (pw (Syn.shift p) (var 0)) :=
        pw_one_le (le_trans Common.one_le_two hp2) (var 0)
      have hstep : Δ ⊢[PRAAx] le (succ (pw (Syn.shift p) (var 0))) (pw (Syn.shift p) (succ (var 0))) := by
        have hmul : Δ ⊢[PRAAx] le (pw (Syn.shift p) (var 0) * two) (pw (Syn.shift p) (var 0) * Syn.shift p) :=
          mul_le_mul_left _ hp2
        have h1s : Δ ⊢[PRAAx] pw (Syn.shift p) (var 0) + one ≐ succ (pw (Syn.shift p) (var 0)) :=
          (add_succ _ zero).eqTrans (congrSucc (add_zero _))
        exact le_congr h1s (pw_succ (Syn.shift p) (var 0)).eqSymm
          (le_trans (add_le_add_left _ h1) (le_congr (by ipra_ring) (.eqRefl _) hmul))
      have hih_s : Δ ⊢[PRAAx] lt (succ (var 0)) (succ (pw (Syn.shift p) (var 0))) :=
        le_congr ((add_succ (succ (var 0)) zero).eqTrans (congrSucc (add_zero _)))
          ((add_succ (pw (Syn.shift p) (var 0)) zero).eqTrans (congrSucc (add_zero _)))
          (add_le_add_right one ih)
      exact lt_of_lt_of_le hih_s hstep
  simpa only [P, lt, le, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-! ## Section 1: Legendre Factorial Bounds and Artin–Hasse Slope `1/(p - 1)` -/

/-- Restated Legendre digit-sum identity: `(p - 1) · v_p(r!) + s_p(r) = r`. -/
theorem pred_mul_val_fact_add_ds {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (r : PTm n) :
    Γ ⊢[PRAAx] monus p one * val p (fact r) + ds p r ≐ r :=
  (add_comm _ _).eqTrans (legendre_sum hp r)

/-- Legendre factorial valuation upper bound: `(p - 1) · v_p(r!) ≤ r` for prime `p`. -/
theorem pred_mul_val_fact_le {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (r : PTm n) :
    Γ ⊢[PRAAx] le (monus p one * val p (fact r)) r :=
  le_congr (.eqRefl _) (pred_mul_val_fact_add_ds hp r) (le_add_right _ _)

/-- For any base `p ≥ 2` and positive `r ≥ 1`, the base-`p` digit sum `s_p(r)` is positive. -/
theorem ds_pos_of_pos {p r : PTm n} (hp : Γ ⊢[PRAAx] le two p) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] le one (ds p r) := by
  let P : Fm PTm (n + 1) :=
    (le one (ds (Syn.shift p) (Syn.shift r))) ⋎ dvd (pw (Syn.shift p) (var 0)) (Syn.shift r)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst r) := by
    refine qfIndUpTo r ⟨trivial, trivial⟩ ?_ ?_
    · simp only [P, le, ds, Fm.subst_or, Fm.subst_eq, PTm.subst_monus, subst_ap2, subst_pairT,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      refine .orI₂ ?_
      exact (congrAp2 remF (.eqRefl r) (pw_zero p)).eqTrans (dvd_of_eq (d' := zero) (one_mul r).eqSymm)
    · simp only [P, le, ds, Fm.subst_or, Fm.subst_eq, PTm.subst_monus, subst_ap2, subst_pairT,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift r) :: P :: Γ.map Fm.shift
      have hP : Δ ⊢[PRAAx]
          (le one (ap2 (sumF Combinatorics.LegendreDigits.dB) (Syn.shift r) (pairT (Syn.shift p) (Syn.shift r)))) ⋎
          dvd (pw (Syn.shift p) (var 0)) (Syn.shift r) := Prf.hyp1
      refine .orE hP (.orI₁ Prf.hyp0) ?_
      let Δd : List (Fm PTm (n + 1)) := dvd (pw (Syn.shift p) (var 0)) (Syn.shift r) :: Δ
      have hdvd : Δd ⊢[PRAAx] dvd (pw (Syn.shift p) (var 0)) (Syn.shift r) := Prf.hyp0
      have hps : Δd ⊢[PRAAx] Syn.shift p ≐ succ (pred (Syn.shift p)) :=
        Common.pos_of_one_le (le_trans Common.one_le_two (shift_le_two hp).wk.wk.wk)
      have hpp : Δd ⊢[PRAAx] pw (Syn.shift p) (var 0) ≐ succ (pred (pw (Syn.shift p) (var 0))) :=
        Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two (shift_le_two hp).wk.wk.wk) (var 0))
      have hqeq : Δd ⊢[PRAAx] Syn.shift r ≐ pw (Syn.shift p) (var 0) * quo (Syn.shift r) (pw (Syn.shift p) (var 0)) :=
        (((div_mod_at (x := Syn.shift r) hpp).andE₁).eqTrans (congrAdd (.eqRefl _) hdvd)).eqTrans (add_zero _)
      let q := quo (Syn.shift r) (pw (Syn.shift p) (var 0))
      refine .orE (zero_or_succ (rem q (Syn.shift p))) ?_ ?_
      · refine .orI₂ ?_
        let Δ0 : List (Fm PTm (n + 1)) := (rem q (Syn.shift p) ≐ zero) :: Δd
        have hqm : Δ0 ⊢[PRAAx] q ≐ Syn.shift p * quo q (Syn.shift p) + rem q (Syn.shift p) :=
          (div_mod_at (x := q) hps.wk).andE₁
        have hq0 : Δ0 ⊢[PRAAx] q ≐ Syn.shift p * quo q (Syn.shift p) :=
          (hqm.eqTrans (congrAdd (.eqRefl _) Prf.hyp0)).eqTrans (add_zero _)
        have hmul : Δ0 ⊢[PRAAx] Syn.shift r ≐ pw (Syn.shift p) (succ (var 0)) * quo q (Syn.shift p) :=
          hqeq.wk.eqTrans ((congrMul (.eqRefl _) hq0).eqTrans ((mul_assoc _ _ _).eqSymm.eqTrans
            (congrMul (pw_succ (Syn.shift p) (var 0)).eqSymm (.eqRefl _))))
        have hpsucc : Δ0 ⊢[PRAAx] pw (Syn.shift p) (succ (var 0)) ≐ succ (pred (pw (Syn.shift p) (succ (var 0)))) :=
          Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two (shift_le_two hp).wk.wk.wk.wk) (succ (var 0)))
        exact (congrAp2 remF (.eqRefl _) hpsucc).eqTrans
          (dvd_of_eq (hmul.eqTrans (congrMul hpsucc (.eqRefl _))))
      · refine .orI₁ ?_
        let Δs : List (Fm PTm (n + 1)) := (rem q (Syn.shift p) ≐ succ (pred (rem q (Syn.shift p)))) :: Δd
        have hdig : Δs ⊢[PRAAx] le one (rem q (Syn.shift p)) :=
          Common.one_le_of_pos (Prf.hyp0 : Δs ⊢[PRAAx] _)
        have hlt_r : Δs ⊢[PRAAx] lt (var 0) (Syn.shift r) := (Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk
        have hhead : Δs ⊢[PRAAx] le (ap2 (sumF Combinatorics.LegendreDigits.dB) (succ (var 0)) (pairT (Syn.shift p) (Syn.shift r)))
            (ap2 (sumF Combinatorics.LegendreDigits.dB) (Syn.shift r) (pairT (Syn.shift p) (Syn.shift r))) := by
          have hr1 := eq_add_of_le hlt_r
          exact le_congr (.eqRefl _)
            ((congrAp2 (sumF Combinatorics.LegendreDigits.dB) hr1 (.eqRefl _)).eqTrans
              (sum_split Combinatorics.LegendreDigits.dB (succ (var 0)) (monus (Syn.shift r) (succ (var 0))) (pairT (Syn.shift p) (Syn.shift r)))).eqSymm
            (le_add_right _ _)
        have hstep : Δs ⊢[PRAAx] le (inst2 Combinatorics.LegendreDigits.dB (var 0) (pairT (Syn.shift p) (Syn.shift r)))
            (ap2 (sumF Combinatorics.LegendreDigits.dB) (succ (var 0)) (pairT (Syn.shift p) (Syn.shift r))) :=
          le_congr (.eqRefl _) (sum_succ Combinatorics.LegendreDigits.dB (var 0) _).eqSymm (le_add_left _ _)
        exact le_trans hdig (le_congr (dB_at (var 0) (Syn.shift p) (Syn.shift r)) (.eqRefl _)
          (le_trans hstep hhead))
  simp only [P, le, ds, Fm.subst_or, Fm.subst_eq, PTm.subst_monus, subst_ap2, subst_pairT,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at main
  refine .orE main Prf.hyp0 ?_
  have hdvd : (dvd (pw p r) r :: Γ) ⊢[PRAAx] dvd (pw p r) r := Prf.hyp0
  have hlt : (dvd (pw p r) r :: Γ) ⊢[PRAAx] lt r (pw p r) := lt_pw_of_two_le hp.wk r
  have hle : (dvd (pw p r) r :: Γ) ⊢[PRAAx] le (pw p r) r :=
    dvd_le_of_pos hdvd (Common.pos_of_one_le hr.wk)
  exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hlt hle))

/-- Strict Legendre factorial valuation upper bound: `(p - 1) · v_p(r!) < r` for `r ≥ 1`. -/
theorem pred_mul_val_fact_lt_of_pos {p r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le one r) : Γ ⊢[PRAAx] lt (monus p one * val p (fact r)) r := by
  have hds := ds_pos_of_pos (prime_two hp) hr
  have heq := pred_mul_val_fact_add_ds hp r
  have h1 : Γ ⊢[PRAAx] monus p one * val p (fact r) + one ≐ succ (monus p one * val p (fact r)) :=
    (add_succ _ zero).eqTrans (congrSucc (add_zero _))
  exact le_congr h1 heq (add_le_add_left _ hds)

private def pwBody : PTm 2 := pw (var 1) (var 0)

/-- Finite geometric sum `∑_{i < j} p^i`. -/
def geomSum (p j : PTm n) : PTm n := ap2 (sumF pwBody) j p

theorem geomSum_zero (p : PTm n) : Γ ⊢[PRAAx] geomSum p zero ≐ zero :=
  sum_zero pwBody p

theorem geomSum_succ (p j : PTm n) : Γ ⊢[PRAAx] geomSum p (succ j) ≐ geomSum p j + pw p j := by
  have h := sum_succ (Γ := Γ) pwBody j p
  have hi : Syn.subst ![j, p] pwBody = pw p j := by
    simp only [pwBody, subst_pw_local, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hi] at h
  exact h

/-- Geometric sum identity `(p - 1) · (∑_{i < j} p^i) + 1 = p^j` for `p ≥ 1`. -/
theorem pred_mul_geomSum_add_one (p j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] monus p one * geomSum p j + one ≐ pw p j := by
  let P : Fm PTm (n + 1) :=
    monus (Syn.shift p) one * geomSum (Syn.shift p) (var 0) + one ≐ pw (Syn.shift p) (var 0)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst j) := by
    refine qfIndUpTo j trivial ?_ ?_
    · simp only [P, geomSum, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact ((congrAdd ((congrMul (.eqRefl _) (sum_zero pwBody p)).eqTrans (mul_zero _))
        (.eqRefl one)).eqTrans (zero_add one)).eqTrans (pw_zero p).eqSymm
    · simp only [P, geomSum, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift j) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] monus (Syn.shift p) one * geomSum (Syn.shift p) (var 0) + one ≐
          pw (Syn.shift p) (var 0) := Prf.hyp1
      have hps : Δ ⊢[PRAAx] Syn.shift p ≐ monus (Syn.shift p) one + one :=
        (eq_add_of_le (shift_le_one hp).wk.wk).eqTrans (add_comm _ _)
      have hstep := geomSum_succ (Γ := Δ) (Syn.shift p) (var 0)
      have h1 : Δ ⊢[PRAAx] monus (Syn.shift p) one * geomSum (Syn.shift p) (succ (var 0)) + one ≐
          (monus (Syn.shift p) one * geomSum (Syn.shift p) (var 0) + one) +
            monus (Syn.shift p) one * pw (Syn.shift p) (var 0) := by
        exact (congrAdd (congrMul (.eqRefl _) hstep) (.eqRefl one)).eqTrans (by ipra_ring)
      have h2 : Δ ⊢[PRAAx] pw (Syn.shift p) (var 0) + monus (Syn.shift p) one * pw (Syn.shift p) (var 0) ≐
          (monus (Syn.shift p) one + one) * pw (Syn.shift p) (var 0) := by ipra_ring
      have h3 : Δ ⊢[PRAAx] (monus (Syn.shift p) one + one) * pw (Syn.shift p) (var 0) ≐
          pw (Syn.shift p) (succ (var 0)) :=
        ((congrMul hps.eqSymm (.eqRefl _)).eqTrans (mul_comm _ _)).eqTrans (pw_succ (Syn.shift p) (var 0)).eqSymm
      exact h1.eqTrans ((congrAdd ih (.eqRefl _)).eqTrans (h2.eqTrans h3))
  simpa only [P, geomSum, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-- For `p ≥ 1`, every term of `geomSum p j` is at least `1`, so `j ≤ geomSum p j`. -/
theorem self_le_geomSum (p j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le j (geomSum p j) := by
  let P : Fm PTm (n + 1) := le (var 0) (geomSum (Syn.shift p) (var 0))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst j) := by
    refine qfIndUpTo j trivial ?_ ?_
    · simp only [P, le, geomSum, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact zero_le _
    · simp only [P, le, geomSum, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift j) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] le (var 0) (geomSum (Syn.shift p) (var 0)) := Prf.hyp1
      have h1 : Δ ⊢[PRAAx] le one (pw (Syn.shift p) (var 0)) :=
        pw_one_le (shift_le_one hp).wk.wk (var 0)
      exact le_congr ((add_succ _ zero).eqTrans (congrSucc (add_zero _)))
        (geomSum_succ (Syn.shift p) (var 0)).eqSymm
        (Common.add_le_add ih h1)
  simpa only [P, le, geomSum, Fm.subst_eq, PTm.subst_monus, subst_ap2,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-- Exponent inequality `(p - 1) · j + 1 ≤ p^j` for all `p ≥ 1` and `j`. -/
theorem artin_hasse_exp_lower (p j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le (monus p one * j + one) (pw p j) :=
  le_congr (.eqRefl _) (pred_mul_geomSum_add_one p j hp)
    (add_le_add_right _ (mul_le_mul_left _ (self_le_geomSum p j hp)))

/-- Every term `(π^{p^j} / p^j)^r / r!` of the Artin–Hasse exponential `E_p(π Z)` has nonnegative
`p`-adic valuation: cleared by `p - 1`, `(p - 1) · (r j + v_p(r!)) ≤ r · p^j`. -/
theorem artin_hasse_factor_nonneg {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (j r : PTm n) :
    Γ ⊢[PRAAx] le (monus p one * (r * j + val p (fact r))) (r * pw p j) := by
  have h1 := artin_hasse_exp_lower p j (le_trans Common.one_le_two hp.andE₁)
  have h2 := pred_mul_val_fact_le hp r
  ipra_le 𝔞 r * sl h1 + sl h2

/-! ## Section 2: Dwork Splitting Valuation Slope `d_p = (p - 1)/p^2` for `j ≥ 2` -/

/-- Exact base equality at `j = 2`: `p^2 · (geomSum p 2 - 2) = p^2 · (p - 1)`. -/
theorem dwork_geom_base_two (p : PTm n) :
    Γ ⊢[PRAAx] (p * p) * monus (geomSum p two) two ≐ pw p two * monus p one := by
  have hp2 : Γ ⊢[PRAAx] pw p two ≐ p * p :=
    (pw_succ p one).eqTrans (congrMul ((pw_succ p zero).eqTrans
      ((congrMul (pw_zero p) (.eqRefl p)).eqTrans (one_mul p))) (.eqRefl p))
  have hg2 : Γ ⊢[PRAAx] geomSum p two ≐ one + p :=
    (geomSum_succ p one).eqTrans (congrAdd ((geomSum_succ p zero).eqTrans
      ((congrAdd (geomSum_zero p) (pw_zero p)).eqTrans (zero_add one)))
      ((pw_succ p zero).eqTrans ((congrMul (pw_zero p) (.eqRefl p)).eqTrans (one_mul p))))
  have hm : Γ ⊢[PRAAx] monus (one + p) two ≐ monus p one := by
    have h1 : Γ ⊢[PRAAx] one + p ≐ succ p := (succ_add zero p).eqTrans (congrSucc (zero_add p))
    have h2 : Γ ⊢[PRAAx] two ≐ succ one := .eqRefl two
    exact (congrMonus h1 h2).eqTrans (succ_monus_succ p one)
  exact (congrMul hp2.eqSymm ((congrMonus hg2 (.eqRefl two)).eqTrans hm))

/-- Exact step identity for `j = k + 2 ↦ k + 3`:
the excess of `p^2 (geomSum p j - j)` over `p^j (p - 1)` grows by `p^2 ((2p - 1) p^k - 1)`,
matching OpenAI `main.tex` line 5301 verbatim. -/
theorem dwork_geom_step_exact (p k : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx]
      ((p * p) * monus (geomSum p (succ (k + two))) (succ (k + two)) +
        pw p (k + two) * monus p one) ≐
      ((p * p) * monus (geomSum p (k + two)) (k + two) +
        pw p (succ (k + two)) * monus p one) +
      (p * p) * monus (monus (two * p) one * pw p k) one := by
  let j := k + two
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp
  have hj_le : Γ ⊢[PRAAx] le j (geomSum p j) := self_le_geomSum p j hp1
  have h1_le_pj : Γ ⊢[PRAAx] le one (pw p j) := pw_one_le hp1 j
  have hstep_m : Γ ⊢[PRAAx] monus (geomSum p (succ j)) (succ j) ≐
      monus (geomSum p j) j + monus (pw p j) one := by
    have hg := geomSum_succ (Γ := Γ) p j
    have e1 := eq_add_of_le hj_le
    have e2 := eq_add_of_le h1_le_pj
    have hsum : Γ ⊢[PRAAx] geomSum p (succ j) ≐ succ j + (monus (geomSum p j) j + monus (pw p j) one) :=
      hg.eqTrans ((congrAdd e1 e2).eqTrans (by ipra_ring))
    exact (congrMonus hsum (.eqRefl (succ j))).eqTrans (add_monus' _ _)
  have hpj_eq : Γ ⊢[PRAAx] pw p j ≐ (p * p) * pw p k := by
    have h2 : Γ ⊢[PRAAx] pw p two ≐ p * p :=
      (pw_succ p one).eqTrans (congrMul ((pw_succ p zero).eqTrans
        ((congrMul (pw_zero p) (.eqRefl p)).eqTrans (one_mul p))) (.eqRefl p))
    exact (pw_add p k two).eqTrans ((congrMul (.eqRefl (pw p k)) h2).eqTrans (mul_comm _ _))
  have h2p_ge2 : Γ ⊢[PRAAx] le two (two * p) :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hp1)
  have h2p_ge : Γ ⊢[PRAAx] le one (two * p) :=
    le_trans Common.one_le_two h2p_ge2
  have h2p_pred_ge1 : Γ ⊢[PRAAx] le one (monus (two * p) one) :=
    Common.one_le_monus_of_lt one (two * p) h2p_ge2
  have hgap_ge : Γ ⊢[PRAAx] le one (monus (two * p) one * pw p k) :=
    Common.one_le_mul _ _ h2p_pred_ge1 (pw_one_le hp1 k)
  have heq_p : Γ ⊢[PRAAx] p ≐ monus p one + one := (eq_add_of_le hp1).eqTrans (add_comm _ _)
  have heq_2p : Γ ⊢[PRAAx] two * p ≐ monus (two * p) one + one :=
    (eq_add_of_le h2p_ge).eqTrans (add_comm _ _)
  have heq_gap : Γ ⊢[PRAAx] monus (two * p) one * pw p k ≐
      monus (monus (two * p) one * pw p k) one + one :=
    (eq_add_of_le hgap_ge).eqTrans (add_comm _ _)
  have heq_pj : Γ ⊢[PRAAx] pw p j ≐ monus (pw p j) one + one :=
    (eq_add_of_le h1_le_pj).eqTrans (add_comm _ _)
  have h_inc : Γ ⊢[PRAAx] (p * p) * monus (pw p j) one + pw p j * monus p one ≐
      pw p (succ j) * monus p one + (p * p) * monus (monus (two * p) one * pw p k) one := by
    have hps := pw_succ (Γ := Γ) p j
    have h_pj_p : Γ ⊢[PRAAx] pw p j * monus p one + pw p j ≐ pw p j * p :=
      (by ipra_ring : Γ ⊢[PRAAx] _ ≐ pw p j * (monus p one + one)).eqTrans (congrMul (.eqRefl _) heq_p.eqSymm)
    have h_2p_eq : Γ ⊢[PRAAx] (p * p) * (monus (two * p) one * pw p k) + pw p j ≐
        two * p * pw p j :=
      ((congrAdd (by ipra_ring : Γ ⊢[PRAAx] _ ≐ monus (two * p) one * ((p * p) * pw p k))
          (.eqRefl (pw p j))).eqTrans
        ((congrAdd (congrMul (.eqRefl _) hpj_eq.eqSymm) (.eqRefl _)).eqTrans
          (by ipra_ring : Γ ⊢[PRAAx] _ ≐ (monus (two * p) one + one) * pw p j))).eqTrans
        (congrMul heq_2p.eqSymm (.eqRefl _))
    have h_ps_p : Γ ⊢[PRAAx] pw p (succ j) * monus p one + pw p j * p ≐ pw p j * (p * p) :=
      ((congrAdd (congrMul hps (.eqRefl _)) (.eqRefl _)).eqTrans
        (by ipra_ring : Γ ⊢[PRAAx] _ ≐ pw p j * p * (monus p one + one))).eqTrans
        ((congrMul (.eqRefl _) heq_p.eqSymm).eqTrans (by ipra_ring))
    have h_lhs : Γ ⊢[PRAAx]
        ((p * p) * monus (pw p j) one + pw p j * monus p one) + (p * p + pw p j) ≐
        pw p j * (p * p) + pw p j * p :=
      (by ipra_ring : Γ ⊢[PRAAx] _ ≐
        (p * p) * (monus (pw p j) one + one) + (pw p j * monus p one + pw p j)).eqTrans
        (congrAdd ((congrMul (.eqRefl _) heq_pj.eqSymm).eqTrans (mul_comm _ _)) h_pj_p)
    have h_rhs : Γ ⊢[PRAAx]
        (pw p (succ j) * monus p one + (p * p) * monus (monus (two * p) one * pw p k) one) +
          (p * p + pw p j) ≐
        pw p j * (p * p) + pw p j * p := by
      have h1 : Γ ⊢[PRAAx]
          (pw p (succ j) * monus p one + (p * p) * monus (monus (two * p) one * pw p k) one) +
            (p * p + pw p j) ≐
          pw p (succ j) * monus p one +
            ((p * p) * (monus (monus (two * p) one * pw p k) one + one) + pw p j) := by ipra_ring
      have h2 := h1.eqTrans (congrAdd (.eqRefl _)
        ((congrAdd (congrMul (.eqRefl _) heq_gap.eqSymm) (.eqRefl _)).eqTrans h_2p_eq))
      have h3 : Γ ⊢[PRAAx] pw p (succ j) * monus p one + two * p * pw p j ≐
          (pw p (succ j) * monus p one + pw p j * p) + pw p j * p := by ipra_ring
      exact h2.eqTrans (h3.eqTrans (congrAdd h_ps_p (.eqRefl _)))
    exact add_right_cancel (h_lhs.eqTrans h_rhs.eqSymm)
  ipra_lc
    𝔞 (p * p) * natEq hstep_m +
    natEq h_inc

/-- Key Dwork geometric inequality for all `j = k + 2 ≥ 2`:
`p^j · (p - 1) ≤ p^2 · (geomSum p j - j)`. -/
theorem dwork_geom_lower (p k : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (pw p (k + two) * monus p one) ((p * p) * monus (geomSum p (k + two)) (k + two)) := by
  let P : Fm PTm (n + 1) :=
    le (pw (Syn.shift p) (var 0 + two) * monus (Syn.shift p) one)
      ((Syn.shift p * Syn.shift p) * monus (geomSum (Syn.shift p) (var 0 + two)) (var 0 + two))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    refine qfIndUpTo k trivial ?_ ?_
    · simp only [P, le, geomSum, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr
        (congrMul (congrPw (.eqRefl p) (zero_add two)) (.eqRefl _)).eqSymm
        (congrMul (.eqRefl _) (congrMonus (congrAp2 (sumF pwBody) (zero_add two) (.eqRefl p)) (zero_add two))).eqSymm
        (le_congr (dwork_geom_base_two p) (.eqRefl _) (le_refl _))
    · simp only [P, le, geomSum, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift k) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx]
          le (pw (Syn.shift p) (var 0 + two) * monus (Syn.shift p) one)
            ((Syn.shift p * Syn.shift p) * monus (geomSum (Syn.shift p) (var 0 + two)) (var 0 + two)) := Prf.hyp1
      have hp2Δ : Δ ⊢[PRAAx] le two (Syn.shift p) := (shift_le_two hp).wk.wk
      have hstep := dwork_geom_step_exact (Γ := Δ) (Syn.shift p) (var 0) hp2Δ
      have hadd := add_le_add_right (pw (Syn.shift p) (succ (var 0 + two)) * monus (Syn.shift p) one) ih
      have hdrop : Δ ⊢[PRAAx]
          le ((Syn.shift p * Syn.shift p) * monus (geomSum (Syn.shift p) (var 0 + two)) (var 0 + two) +
              pw (Syn.shift p) (succ (var 0 + two)) * monus (Syn.shift p) one)
            ((Syn.shift p * Syn.shift p) * monus (geomSum (Syn.shift p) (succ (var 0 + two))) (succ (var 0 + two)) +
              pw (Syn.shift p) (var 0 + two) * monus (Syn.shift p) one) :=
        le_congr (.eqRefl _) hstep.eqSymm (le_add_right _ _)
      have hcancel := le_of_add_le_add_right
        (le_congr (add_comm _ _) (.eqRefl _) (le_trans hadd hdrop))
      exact le_congr (congrMul (congrPw (.eqRefl _) (succ_add (var 0) two).eqSymm) (.eqRefl _))
        (congrMul (.eqRefl _) (congrMonus (congrAp2 (sumF pwBody) (succ_add (var 0) two).eqSymm (.eqRefl _))
          (succ_add (var 0) two).eqSymm)) hcancel
  simpa only [P, le, geomSum, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-- **Dwork Splitting-Function Factor Valuation Bound (`main.tex` line 5298)**:
for every prime `p`, every `j = k + 2 ≥ 2`, and every `r`, the degree `r · p^j` coefficient of
`exp(-(π Z)^{p^j} / p^j)` has `p`-adic valuation at least `r · p^j · d_p` with `d_p = (p - 1)/p^2`.
Cleared by `p^2 · (p - 1)`:
`p^2 (p - 1) (r j + v_p(r!)) + r p^j (p - 1)^2 ≤ p^2 r p^j`. -/
theorem dwork_factor_cleared_valuation {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (k r : PTm n) :
    let j := k + two
    Γ ⊢[PRAAx] le ((p * p) * monus p one * (r * j + val p (fact r)) +
        r * pw p j * (monus p one * monus p one))
      ((p * p) * (r * pw p j)) := by
  let j := k + two
  have hp2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp2
  have hgeom : Γ ⊢[PRAAx] le (pw p j * monus p one) ((p * p) * monus (geomSum p j) j) :=
    dwork_geom_lower p k hp2
  have hj_le := self_le_geomSum p j hp1
  have hsplit : Γ ⊢[PRAAx] pw p j ≐ monus p one * j + one + monus p one * monus (geomSum p j) j := by
    have e1 := pred_mul_geomSum_add_one p j hp1
    have e2 := eq_add_of_le hj_le
    exact e1.eqSymm.eqTrans ((congrAdd (congrMul (.eqRefl _) e2) (.eqRefl one)).eqTrans (by ipra_ring))
  have hfact := pred_mul_val_fact_le hp r
  have h1 := mul_le_mul_left (p * p) hfact
  have h2 := mul_le_mul_left (r * monus p one) hgeom
  have h3 := add_le_add_left ((p * p) * monus p one * (r * j)) (Common.add_le_add h1 h2)
  have hlhs : Γ ⊢[PRAAx]
      ((p * p) * monus p one * (r * j) +
        ((p * p) * (monus p one * val p (fact r)) +
          r * monus p one * (pw p j * monus p one))) ≐
      ((p * p) * monus p one * (r * j + val p (fact r)) +
        r * pw p j * (monus p one * monus p one)) := by ipra_ring
  have hrhs : Γ ⊢[PRAAx]
      ((p * p) * monus p one * (r * j) +
        ((p * p) * r + r * monus p one * ((p * p) * monus (geomSum p j) j))) ≐
      ((p * p) * (r * pw p j)) :=
    (by ipra_ring : Γ ⊢[PRAAx] _ ≐
      (p * p) * (r * (monus p one * j + one + monus p one * monus (geomSum p j) j))).eqTrans
      (congrMul (.eqRefl _) (congrMul (.eqRefl r) hsplit.eqSymm))
  exact le_congr hlhs hrhs h3

/-- **Dwork Congruence-Error Factor Valuation Bound (`main.tex` line 5278)**:
for `p ∣ (x^p - z)`, the degree `r · p` term `(π (x^p - z))^r / r!` has `p`-adic valuation at least
`r · p · d_p = r (p - 1)/p`. Cleared by `p · (p - 1)`:
`p (p - 1) v_p(r!) + r (p - 1)^2 ≤ r p^2`. -/
theorem dwork_congruence_factor_valuation {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (r : PTm n) :
    Γ ⊢[PRAAx] le (p * monus p one * val p (fact r) + r * (monus p one * monus p one))
      (r * (p * p)) := by
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp.andE₁
  have hfact := pred_mul_val_fact_le hp r
  have h1 : Γ ⊢[PRAAx] le (p * (monus p one * val p (fact r))) (p * r) :=
    mul_le_mul_left p hfact
  have h2 : Γ ⊢[PRAAx] le (monus p one) p := Common.monus_le_self p one
  have h3 : Γ ⊢[PRAAx] le (monus p one * monus p one + p) (p * p) := by
    have he : Γ ⊢[PRAAx] p ≐ monus p one + one := (eq_add_of_le hp1).eqTrans (add_comm _ _)
    have hmul : Γ ⊢[PRAAx] (monus p one + one) * p ≐ p * p := congrMul he.eqSymm (.eqRefl p)
    have hadd : Γ ⊢[PRAAx] monus p one * p + p ≐ p * p :=
      (by ipra_ring : Γ ⊢[PRAAx] monus p one * p + p ≐ (monus p one + one) * p).eqTrans hmul
    exact le_congr (.eqRefl _) hadd (add_le_add_right p (mul_le_mul_left (monus p one) h2))
  ipra_le sl h1 + 𝔞 r * sl h3

/-- Product preservation (Cauchy additivity) of the cleared Dwork valuation slope `d_p = (p - 1)/p^2`. -/
theorem dwork_slope_add {p d₁ d₂ V₁ V₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] le (d₁ * (monus p one * monus p one)) V₁)
    (h₂ : Γ ⊢[PRAAx] le (d₂ * (monus p one * monus p one)) V₂) :
    Γ ⊢[PRAAx] le ((d₁ + d₂) * (monus p one * monus p one)) (V₁ + V₂) :=
  le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add h₁ h₂)

/-! ## Section 3: Tag-Count Truncated Addition, Stepanov–Binomial Bound, and Dwork Contradiction -/

/-- `m`-truncated tag addition: `min(m, t₁ + t₂)`. -/
def tagCombine (m t₁ t₂ : PTm n) : PTm n :=
  monus m (monus m (t₁ + t₂))

private theorem tagCombine_eq_of_le {m t₁ t₂ : PTm n} (h : Γ ⊢[PRAAx] le (t₁ + t₂) m) :
    Γ ⊢[PRAAx] tagCombine m t₁ t₂ ≐ t₁ + t₂ := by
  unfold tagCombine
  have e := eq_add_of_le h
  exact (congrMonus e (.eqRefl _)).eqTrans (add_monus _ _)

private theorem tagCombine_eq_cap {m t₁ t₂ : PTm n} (h : Γ ⊢[PRAAx] le m (t₁ + t₂)) :
    Γ ⊢[PRAAx] tagCombine m t₁ t₂ ≐ m := by
  unfold tagCombine
  exact (congrMonus (.eqRefl m) h).eqTrans (monus_zero m)

/-- `tagCombine m t₁ t₂ ≤ m`. -/
theorem tagCombine_le_cap (m t₁ t₂ : PTm n) :
    Γ ⊢[PRAAx] le (tagCombine m t₁ t₂) m :=
  Common.monus_le_self m _

/-- Commutativity of `m`-truncated tag addition. -/
theorem tagCombine_comm (m t₁ t₂ : PTm n) :
    Γ ⊢[PRAAx] tagCombine m t₁ t₂ ≐ tagCombine m t₂ t₁ := by
  unfold tagCombine
  exact congrMonus (.eqRefl m) (congrMonus (.eqRefl m) (add_comm t₁ t₂))

/-- Associativity of `m`-truncated tag addition. -/
theorem tagCombine_assoc (m t₁ t₂ t₃ : PTm n) :
    Γ ⊢[PRAAx] tagCombine m (tagCombine m t₁ t₂) t₃ ≐ tagCombine m t₁ (tagCombine m t₂ t₃) := by
  have helper (a b c : PTm n) :
      Γ ⊢[PRAAx] tagCombine m (tagCombine m a b) c ≐ tagCombine m (a + b) c := by
    refine .orE (le_total (a + b) m) ?_ ?_
    · have h1 := tagCombine_eq_of_le (Prf.hyp0 : (le (a + b) m :: Γ) ⊢[PRAAx] _)
      unfold tagCombine
      exact congrMonus (.eqRefl m) (congrMonus (.eqRefl m) (congrAdd h1 (.eqRefl c)))
    · have h1 := tagCombine_eq_cap (Prf.hyp0 : (le m (a + b) :: Γ) ⊢[PRAAx] _)
      let Δ : List (Fm PTm n) := le m (a + b) :: Γ
      have hge1 : Δ ⊢[PRAAx] le m (m + c) := le_add_right m c
      have hge2 : Δ ⊢[PRAAx] le m ((a + b) + c) := le_trans Prf.hyp0 (le_add_right (a + b) c)
      have hmid : Δ ⊢[PRAAx] tagCombine m (tagCombine m a b) c ≐ tagCombine m m c := by
        unfold tagCombine
        exact congrMonus (.eqRefl m) (congrMonus (.eqRefl m) (congrAdd h1 (.eqRefl c)))
      exact hmid.eqTrans ((tagCombine_eq_cap hge1).eqTrans (tagCombine_eq_cap hge2).eqSymm)
  have h1 := helper t₁ t₂ t₃
  have h2 := (tagCombine_comm m t₁ (tagCombine m t₂ t₃)).eqTrans
    ((helper t₂ t₃ t₁).eqTrans (congrMonus (.eqRefl m) (congrMonus (.eqRefl m) (add_comm _ _))))
  exact h1.eqTrans ((congrMonus (.eqRefl m) (congrMonus (.eqRefl m) (add_assoc t₁ t₂ t₃))).eqTrans h2.eqSymm)

/-- Monotonicity of `m`-truncated tag addition. -/
theorem tagCombine_mono {m t₁ t₁' t₂ t₂' : PTm n}
    (h₁ : Γ ⊢[PRAAx] le t₁ t₁') (h₂ : Γ ⊢[PRAAx] le t₂ t₂') :
    Γ ⊢[PRAAx] le (tagCombine m t₁ t₂) (tagCombine m t₁' t₂') := by
  have hs := Common.add_le_add h₁ h₂
  unfold tagCombine
  refine .orE (le_total (t₁' + t₂') m) ?_ ?_
  · let Δ1 : List (Fm PTm n) := le (t₁' + t₂') m :: Γ
    have hle1 : Δ1 ⊢[PRAAx] le (t₁ + t₂) m := le_trans hs.wk Prf.hyp0
    have e1 : Δ1 ⊢[PRAAx] monus m (monus m (t₁ + t₂)) ≐ t₁ + t₂ := tagCombine_eq_of_le hle1
    have e2 : Δ1 ⊢[PRAAx] monus m (monus m (t₁' + t₂')) ≐ t₁' + t₂' := tagCombine_eq_of_le Prf.hyp0
    exact le_congr e1.eqSymm e2.eqSymm hs.wk
  · let Δ2 : List (Fm PTm n) := le m (t₁' + t₂') :: Γ
    have e2 : Δ2 ⊢[PRAAx] monus m (monus m (t₁' + t₂')) ≐ m := tagCombine_eq_cap Prf.hyp0
    exact le_congr (.eqRefl _) e2.eqSymm (Common.monus_le_self m _)

/-- If the left factor already supplies all `m` tags, the combined count is `m`. -/
theorem tagCombine_full_left {m t₁ t₂ : PTm n} (h : Γ ⊢[PRAAx] le m t₁) :
    Γ ⊢[PRAAx] tagCombine m t₁ t₂ ≐ m :=
  tagCombine_eq_cap (le_trans h (le_add_right t₁ t₂))

/-- If the right factor already supplies all `m` tags, the combined count is `m`. -/
theorem tagCombine_full_right {m t₁ t₂ : PTm n} (h : Γ ⊢[PRAAx] le m t₂) :
    Γ ⊢[PRAAx] tagCombine m t₁ t₂ ≐ m :=
  (tagCombine_comm m t₁ t₂).eqTrans (tagCombine_full_left h)

/-- Binomial symmetry `binom ℓ k = binom ℓ (ℓ - k)` for `k ≤ ℓ`. -/
theorem binom_symm {L K : PTm n} (h : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] binom L K ≐ binom L (monus L K) := by
  have hL : Γ ⊢[PRAAx] le (monus L K) L := Common.monus_le_self L K
  have e1 := binom_eq h
  have e2 := binom_eq hL
  have hden : Γ ⊢[PRAAx] bden L K ≐ bden L (monus L K) := by
    have hsub : Γ ⊢[PRAAx] monus L (monus L K) ≐ K :=
      (congrMonus (eq_add_of_le h) (.eqRefl _)).eqTrans (add_monus K _)
    exact (mul_comm (fact K) (fact (monus L K))).eqTrans
      (congrMul (.eqRefl _) (congrFact hsub.eqSymm))
  have hmul : Γ ⊢[PRAAx] bden L K * binom L K ≐ bden L K * binom L (monus L K) :=
    e1.eqSymm.eqTrans (e2.eqTrans (congrMul hden.eqSymm (.eqRefl _)))
  exact Common.mul_cancel_eq (bden_pos L K) hmul

/-- Falling-factorial upper bound: `k! · binom ℓ k ≤ ℓ^k` for all `k ≤ ℓ`. -/
theorem fact_mul_binom_le_pow {L K : PTm n} (h : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] le (fact K * binom L K) (pw L K) := by
  let P : Fm PTm (n + 1) :=
    le (var 0) (Syn.shift L) ⟶ le (fact (var 0) * binom (Syn.shift L) (var 0)) (pw (Syn.shift L) (var 0))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst K) := by
    refine qfIndUpTo K ⟨trivial, trivial⟩ ?_ ?_
    · simp only [P, le, Fm.subst_imp, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      refine .impI ?_
      let Δ0 : List (Fm PTm n) := le zero L :: Γ
      have hb0 : Δ0 ⊢[PRAAx] binom L zero ≐ one := binom_zero' L
      exact le_congr ((congrMul fact_one_eq hb0).eqTrans (one_mul one)).eqSymm (pw_zero L).eqSymm (le_refl one)
    · simp only [P, le, Fm.subst_imp, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI (.impI ?_)
      let Δ : List (Fm PTm (n + 1)) :=
        le (succ (var 0)) (Syn.shift L) :: lt (var 0) (Syn.shift K) :: P :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift L) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] le (fact (var 0) * binom (Syn.shift L) (var 0)) (pw (Syn.shift L) (var 0)) :=
        (Prf.hyp2 : Δ ⊢[PRAAx] P).impE (le_of_lt hlt)
      have e1 := binom_eq (le_of_lt hlt)
      have e2 := binom_eq hlt
      have hm_eq : Δ ⊢[PRAAx] monus (Syn.shift L) (var 0) ≐ succ (monus (Syn.shift L) (succ (var 0))) :=
        add_left_cancel (a := var 0) ((eq_add_of_le (le_of_lt hlt)).eqSymm.eqTrans
          ((eq_add_of_le hlt).eqTrans ((succ_add (var 0) _).eqTrans (add_succ (var 0) _).eqSymm)))
      have hrec : Δ ⊢[PRAAx] fact (succ (var 0)) * binom (Syn.shift L) (succ (var 0)) ≐
          monus (Syn.shift L) (var 0) * (fact (var 0) * binom (Syn.shift L) (var 0)) := by
        have hpos : Δ ⊢[PRAAx] fact (monus (Syn.shift L) (succ (var 0))) ≐
            succ (pred (fact (monus (Syn.shift L) (succ (var 0))))) := fact_pos _
        apply Common.mul_cancel_eq hpos
        have hf1 : Δ ⊢[PRAAx] bden (Syn.shift L) (var 0) * binom (Syn.shift L) (var 0) ≐
            fact (monus (Syn.shift L) (succ (var 0))) *
              (monus (Syn.shift L) (var 0) * (fact (var 0) * binom (Syn.shift L) (var 0))) := by
          unfold bden
          have hfm : Δ ⊢[PRAAx] fact (monus (Syn.shift L) (var 0)) ≐
              fact (monus (Syn.shift L) (succ (var 0))) * monus (Syn.shift L) (var 0) :=
            (congrFact hm_eq).eqTrans
              ((fact_succ_eq (monus (Syn.shift L) (succ (var 0)))).eqTrans
                (congrMul (.eqRefl _) hm_eq.eqSymm))
          exact (congrMul (congrMul (.eqRefl _) hfm) (.eqRefl _)).eqTrans (by ipra_ring)
        have hf2 : Δ ⊢[PRAAx] bden (Syn.shift L) (succ (var 0)) * binom (Syn.shift L) (succ (var 0)) ≐
            fact (monus (Syn.shift L) (succ (var 0))) *
              (fact (succ (var 0)) * binom (Syn.shift L) (succ (var 0))) := by
          unfold bden; ipra_ring
        exact hf2.eqSymm.eqTrans (e2.eqSymm.eqTrans (e1.eqTrans hf1))
      have hle_m : Δ ⊢[PRAAx] le (monus (Syn.shift L) (var 0)) (Syn.shift L) := Common.monus_le_self _ _
      have hmul : Δ ⊢[PRAAx] le (monus (Syn.shift L) (var 0) * (fact (var 0) * binom (Syn.shift L) (var 0)))
          (pw (Syn.shift L) (var 0) * Syn.shift L) :=
        le_trans (mul_le_mul_left _ ih)
          (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left (pw (Syn.shift L) (var 0)) hle_m))
      exact le_congr hrec.eqSymm (pw_succ (Syn.shift L) (var 0)).eqSymm hmul
  simp only [P, le, Fm.subst_imp, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus,
    subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main.impE h

/-- Elementary factorial lower bound: `2^m ≤ 2 · m!` for all `m`. -/
theorem two_pow_le_two_mul_fact (m : PTm n) :
    Γ ⊢[PRAAx] le (pw two m) (two * fact m) := by
  let P : Fm PTm (n + 1) := le (pw two (var 0)) (two * fact (var 0))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst m) := by
    refine qfIndUpTo m trivial ?_ ?_
    · simp only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero]
      exact le_congr (pw_zero two).eqSymm ((congrMul (.eqRefl two) fact_one_eq).eqTrans (Common.mul_one_right two)).eqSymm
        Common.one_le_two
    · simp only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift m) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] le (pw two (var 0)) (two * fact (var 0)) := Prf.hyp1
      refine .orE (zero_or_succ (var 0)) ?_ ?_
      · let Δ0 : List (Fm PTm (n + 1)) := (var 0 ≐ zero) :: Δ
        have h0 : Δ0 ⊢[PRAAx] pw two (succ (var 0)) ≐ two :=
          (congrPw (.eqRefl two) (congrSucc Prf.hyp0)).eqTrans
            ((pw_succ two zero).eqTrans ((congrMul (pw_zero two) (.eqRefl two)).eqTrans (one_mul two)))
        have hf0 : Δ0 ⊢[PRAAx] two * fact (succ (var 0)) ≐ two :=
          (congrMul (.eqRefl two) ((congrFact (congrSucc Prf.hyp0)).eqTrans
            ((fact_succ_eq (zero : PTm (n + 1))).eqTrans ((congrMul fact_one_eq (.eqRefl one)).eqTrans (one_mul one))))).eqTrans
            (Common.mul_one_right two)
        exact le_congr h0.eqSymm hf0.eqSymm (le_refl two)
      · let Δs : List (Fm PTm (n + 1)) := (var 0 ≐ succ (pred (var 0))) :: Δ
        have h2 : Δs ⊢[PRAAx] le two (succ (var 0)) := by
          have := Common.one_le_of_pos (Prf.hyp0 : Δs ⊢[PRAAx] var 0 ≐ succ (pred (var 0)))
          ipra_le sl this
        have hrhs : Δs ⊢[PRAAx] two * fact (succ (var 0)) ≐ two * fact (var 0) * succ (var 0) :=
          (congrMul (.eqRefl two) (fact_succ_eq (var 0))).eqTrans (by ipra_ring)
        have hmul : Δs ⊢[PRAAx] le (pw two (var 0) * two) (two * fact (var 0) * succ (var 0)) :=
          le_trans (mul_le_mul_right two ih.wk) (mul_le_mul_left (two * fact (var 0)) h2)
        exact le_congr (pw_succ two (var 0)).eqSymm hrhs.eqSymm hmul
  simpa only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero] using main

private theorem two_pow_sum_eq (k : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (pw two (var 0))) k zero + one ≐ pw two k := by
  let P : Fm PTm (n + 1) := ap2 (sumF (pw two (var 0))) (var 0) zero + one ≐ pw two (var 0)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    refine qfIndUpTo k trivial ?_ ?_
    · simp only [P, Fm.subst_eq, PTm.subst_add, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero]
      exact ((congrAdd (sum_zero (Γ := Γ) (pw two (var 0)) zero) (.eqRefl one)).eqTrans (zero_add one)).eqTrans (pw_zero two).eqSymm
    · simp only [P, Fm.subst_eq, PTm.subst_add, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift k) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] ap2 (sumF (pw two (var 0))) (var 0) zero + one ≐ pw two (var 0) := Prf.hyp1
      have hinst : Syn.subst ![(var 0 : PTm (n + 1)), zero] (pw two (var 0)) = pw two (var 0) := by
        simp only [subst_pw_local, two, one, ConciseIPRA.PTm.subst_succ,
          ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero]
      have hs := sum_succ (Γ := Δ) (pw two (var 0)) (var 0) zero
      rw [hinst] at hs
      have h2 : Δ ⊢[PRAAx] pw two (succ (var 0)) ≐ pw two (var 0) + pw two (var 0) :=
        (pw_succ two (var 0)).eqTrans (by ipra_ring)
      exact (congrAdd hs (.eqRefl one)).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] _ ≐ (ap2 (sumF (pw two (var 0))) (var 0) zero + one) + pw two (var 0)).eqTrans
          ((congrAdd ih (.eqRefl _)).eqTrans h2.eqSymm))
  simpa only [P, Fm.subst_eq, PTm.subst_add, subst_ap2,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero] using main

/-- Constructive elementary Euler bound `(k + 1)^k ≤ 3 · k^k` for all `k`
(proved via the binomial theorem and `2^m ≤ 2 · m!`, with no real logarithms). -/
theorem succ_pow_le_three_mul_pow (k : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ k) k) (num 3 * pw k k) := by
  have hbt := binomial_at (Γ := Γ) k k
  have htop : Γ ⊢[PRAAx] ap2 (sumF tBody) (succ k) (pairT k k) ≐
      ap2 (sumF tBody) k (pairT k k) + pw k k := by
    have hs := sum_succ (Γ := Γ) tBody k (pairT k k)
    have hsub_t : Syn.subst ![k, pairT k k] tBody =
        binom (fstT (pairT k k)) k * pw (sndT (pairT k k)) k :=
      inst2_t k (pairT k k)
    rw [hsub_t] at hs
    have ht : Γ ⊢[PRAAx] binom (fstT (pairT k k)) k * pw (sndT (pairT k k)) k ≐ pw k k :=
      (congrMul (congrBinom' (fst_pair k k) (.eqRefl k)) (congrPw (snd_pair k k) (.eqRefl k))).eqTrans
        ((congrMul (binom_self' k) (.eqRefl (pw k k))).eqTrans (one_mul _))
    exact hs.eqTrans (congrAdd (.eqRefl _) ht)
  have hlow : Γ ⊢[PRAAx]
      le (pw two k * ap2 (sumF tBody) k (pairT k k))
        (two * pw k k * ap2 (sumF (pw two (var 0))) k zero) := by
    let P : Fm PTm (n + 1) :=
      le (pw two (Syn.shift k) * ap2 (sumF tBody) (var 0) (pairT (Syn.shift k) (Syn.shift k)))
        (two * pw (Syn.shift k) (Syn.shift k) * ap2 (sumF (pw two (var 0))) (var 0) zero)
    have main : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
      refine qfIndUpTo k trivial ?_ ?_
      · simp only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_pairT,
          two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        exact le_congr ((congrMul (.eqRefl _) (sum_zero _ _)).eqTrans (mul_zero _)).eqSymm
          ((congrMul (.eqRefl _) (sum_zero _ zero)).eqTrans (mul_zero _)).eqSymm (le_refl zero)
      · simp only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_pairT,
          two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
          Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift k) :: P :: Γ.map Fm.shift
        have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift k) := Prf.hyp0
        have ih : Δ ⊢[PRAAx]
            le (pw two (Syn.shift k) * ap2 (sumF tBody) (var 0) (pairT (Syn.shift k) (Syn.shift k)))
              (two * pw (Syn.shift k) (Syn.shift k) * ap2 (sumF (pw two (var 0))) (var 0) zero) := Prf.hyp1
        have hs1 := sum_succ (Γ := Δ) tBody (var 0) (pairT (Syn.shift k) (Syn.shift k))
        have hsub1 : Syn.subst ![var 0, pairT (Syn.shift k) (Syn.shift k)] tBody =
            binom (fstT (pairT (Syn.shift k) (Syn.shift k))) (var 0) *
              pw (sndT (pairT (Syn.shift k) (Syn.shift k))) (var 0) :=
          inst2_t (var 0) (pairT (Syn.shift k) (Syn.shift k))
        rw [hsub1] at hs1
        have hs2 := sum_succ (Γ := Δ) (pw two (var 0)) (var 0) zero
        have hi2 : Syn.subst ![(var 0 : PTm (n + 1)), zero] (pw two (var 0)) = pw two (var 0) := by
          simp only [subst_pw_local, two, one, ConciseIPRA.PTm.subst_succ,
            ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero]
        rw [hi2] at hs2
        have hterm : Δ ⊢[PRAAx]
            le (pw two (Syn.shift k) *
                (binom (fstT (pairT (Syn.shift k) (Syn.shift k))) (var 0) *
                  pw (sndT (pairT (Syn.shift k) (Syn.shift k))) (var 0)))
              (two * pw (Syn.shift k) (Syn.shift k) * pw two (var 0)) := by
          have ht : Δ ⊢[PRAAx]
              binom (fstT (pairT (Syn.shift k) (Syn.shift k))) (var 0) *
                pw (sndT (pairT (Syn.shift k) (Syn.shift k))) (var 0) ≐
              binom (Syn.shift k) (var 0) * pw (Syn.shift k) (var 0) :=
            congrMul (congrBinom' (fst_pair _ _) (.eqRefl _)) (congrPw (snd_pair _ _) (.eqRefl _))
          have hk_split : Δ ⊢[PRAAx] Syn.shift k ≐ var 0 + monus (Syn.shift k) (var 0) :=
            eq_add_of_le (le_of_lt hlt)
          have h2split : Δ ⊢[PRAAx] pw two (Syn.shift k) ≐
              pw two (var 0) * pw two (monus (Syn.shift k) (var 0)) :=
            (congrPw (.eqRefl two) hk_split).eqTrans (pw_add two (var 0) (monus (Syn.shift k) (var 0)))
          have hksplit : Δ ⊢[PRAAx] pw (Syn.shift k) (Syn.shift k) ≐
              pw (Syn.shift k) (var 0) * pw (Syn.shift k) (monus (Syn.shift k) (var 0)) :=
            (congrPw (.eqRefl _) hk_split).eqTrans (pw_add (Syn.shift k) (var 0) (monus (Syn.shift k) (var 0)))
          have hfact2 := two_pow_le_two_mul_fact (Γ := Δ) (monus (Syn.shift k) (var 0))
          have hfb := fact_mul_binom_le_pow (Common.monus_le_self (Γ := Δ) (Syn.shift k) (var 0))
          have hsym := binom_symm (le_of_lt hlt)
          have hfb' : Δ ⊢[PRAAx] le (fact (monus (Syn.shift k) (var 0)) * binom (Syn.shift k) (var 0))
              (pw (Syn.shift k) (monus (Syn.shift k) (var 0))) :=
            le_congr (congrMul (.eqRefl _) hsym.eqSymm) (.eqRefl _) hfb
          exact le_congr (congrMul h2split ht).eqSymm (congrMul (congrMul (.eqRefl two) hksplit) (.eqRefl _)).eqSymm
            (by ipra_le 𝔞 (pw two (var 0)) * 𝔞 (pw (Syn.shift k) (var 0)) * 𝔞 (binom (Syn.shift k) (var 0)) * sl hfact2 +
                  2 * 𝔞 (pw two (var 0)) * 𝔞 (pw (Syn.shift k) (var 0)) * sl hfb')
        exact le_congr (congrMul (.eqRefl _) hs1).eqSymm (congrMul (.eqRefl _) hs2).eqSymm
          (le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add ih hterm))
    simpa only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_pairT,
      two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main
  have hsum := two_pow_sum_eq (Γ := Γ) k
  apply Common.mul_cancel_le (pw_one_le Common.one_le_two k)
  have hcomb : Γ ⊢[PRAAx] le (pw two k * (ap2 (sumF tBody) k (pairT k k) + pw k k))
      (pw two k * (num 3 * pw k k)) := by
    have h2s : Γ ⊢[PRAAx] le (ap2 (sumF (pw two (var 0))) k zero) (pw two k) :=
      le_congr (.eqRefl _) hsum (le_add_right _ one)
    ipra_le sl hlow + 2 * 𝔞 (pw k k) * sl h2s
  exact le_congr (congrMul (.eqRefl _) (htop.eqSymm.eqTrans hbt)) (.eqRefl _) hcomb

/-- Constructive factorial bound `k^k ≤ 3^k · k!` for all `k`. -/
theorem self_pow_le_three_pow_mul_fact (k : PTm n) :
    Γ ⊢[PRAAx] le (pw k k) (pw (num 3) k * fact k) := by
  let P : Fm PTm (n + 1) := le (pw (var 0) (var 0)) (pw (num 3) (var 0) * fact (var 0))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    refine qfIndUpTo k trivial ?_ ?_
    · simp only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
        num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero]
      exact le_congr (pw_zero zero).eqSymm
        ((congrMul (pw_zero (num 3)) fact_one_eq).eqTrans (one_mul one)).eqSymm (le_refl one)
    · simp only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
        num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift k) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] le (pw (var 0) (var 0)) (pw (num 3) (var 0) * fact (var 0)) := Prf.hyp1
      have heul := succ_pow_le_three_mul_pow (Γ := Δ) (var 0)
      have hrhs : Δ ⊢[PRAAx] pw (num 3) (succ (var 0)) * fact (succ (var 0)) ≐
          num 3 * succ (var 0) * (pw (num 3) (var 0) * fact (var 0)) :=
        (congrMul (pw_succ (num 3) (var 0)) (fact_succ_eq (var 0))).eqTrans (by ipra_ring)
      have hmul : Δ ⊢[PRAAx] le (pw (succ (var 0)) (var 0) * succ (var 0))
          (num 3 * succ (var 0) * (pw (num 3) (var 0) * fact (var 0))) :=
        le_trans (mul_le_mul_right (succ (var 0)) heul)
          (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 3 * succ (var 0)) ih))
      exact le_congr (pw_succ (succ (var 0)) (var 0)).eqSymm hrhs.eqSymm hmul
  simpa only [P, le, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus, subst_ap2,
    num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero] using main

/-- Combined binomial envelope: `k^k · binom ℓ k ≤ (3 ℓ)^k` for all `k ≤ ℓ`. -/
theorem pow_mul_binom_le_three_mul_pow {L K : PTm n} (h : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] le (pw K K * binom L K) (pw (num 3 * L) K) := by
  have h1 := self_pow_le_three_pow_mul_fact (Γ := Γ) K
  have h2 := fact_mul_binom_le_pow h
  have h3 : Γ ⊢[PRAAx] pw (num 3 * L) K ≐ pw (num 3) K * pw L K := mul_pw (num 3) L K
  exact le_congr (.eqRefl _) h3.eqSymm (by ipra_le 𝔞 (binom L K) * sl h1 + 𝔞 (pw (num 3) K) * sl h2)

/-- **Stepanov–Binomial Exponential Degree-Suppression Bound (`main.tex` line 1192)**:
if `2^{k R} ≤ binom ℓ k` for `1 ≤ k ≤ ℓ`, then `k · 2^R ≤ 3 · ℓ` (i.e. `k / ℓ ≤ 3 · 2^{-R}`,
the constructive dyadic counterpart of `k / ℓ ≤ e^{1 - R}`). -/
theorem stepanov_binomial_degree_fraction {L K R : PTm n}
    (hK1 : Γ ⊢[PRAAx] le one K) (hKL : Γ ⊢[PRAAx] le K L)
    (hbin : Γ ⊢[PRAAx] le (pw two (K * R)) (binom L K)) :
    Γ ⊢[PRAAx] le (K * pw two R) (num 3 * L) := by
  have hpow : Γ ⊢[PRAAx] le (pw (K * pw two R) K) (pw (num 3 * L) K) := by
    have hmul : Γ ⊢[PRAAx] pw (K * pw two R) K ≐ pw K K * pw two (K * R) :=
      (mul_pw K (pw two R) K).eqTrans
        (congrMul (.eqRefl _) ((pw_pow two R K).eqTrans (congrPw (.eqRefl two) (mul_comm R K))))
    exact le_congr hmul.eqSymm (.eqRefl _)
      (le_trans (mul_le_mul_left (pw K K) hbin) (pow_mul_binom_le_three_mul_pow hKL))
  exact pw_inj_le hK1 hpow

/-- Dwork `d_p`-weighted prime-power exponent body `isP(p) · E(p, x) · ⌊k m (p - 1) / p^2⌋`. -/
def dworkPrimeExpBody (E : PTm 2) : PTm 2 :=
  isP (var 0) * inst2 E (var 0) (fstT (var 1)) *
    quo (fstT (sndT (var 1)) * sndT (sndT (var 1)) * monus (var 0) one) (var 0 * var 0)

/-- Multi-prime Dwork `d_p`-weighted determinant vanishing: if a determinant `D < 2^{B_arch}`
is divisible by every prime `p < P` to power `dworkPrimeExpBody E(p, (x, (k, m)))` and the
`blog(p)`-weighted sum is at least `B_arch`, then `D = 0`. -/
theorem dwork_det_zero_of_prime_excess (E : PTm 2) (P x k m D B_arch : PTm n)
    (hdvd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶
      (isP (var 0) ≐ one) ⟶
      dvd (pw (var 0) (inst2 (dworkPrimeExpBody E) (var 0) (Syn.shift (pairT x (pairT k m))))) (Syn.shift D)))
    (harch : Γ ⊢[PRAAx] lt D (pw two B_arch))
    (hexcess : Γ ⊢[PRAAx] le B_arch
      (ap2 (sumF (primeBlogWeightBody (dworkPrimeExpBody E))) P (pairT x (pairT k m)))) :
    Γ ⊢[PRAAx] D ≐ zero :=
  det_zero_of_blog_divisibility_gt_arch (dworkPrimeExpBody E) P (pairT x (pairT k m)) D B_arch
    hdvd harch hexcess

/-- **Dwork Multi-Prime Tag-Saving Contradiction**: combines `dworkPrimeExpBody` prime-power
divisibility with `D ≥ 1` and `D < 2^{B_arch}` to derive `⊥` in embedded iPRA. -/
theorem dwork_contradiction_of_nonzero_det (E : PTm 2) (P x k m D B_arch : PTm n)
    (hpos : Γ ⊢[PRAAx] le one D)
    (hdvd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶
      (isP (var 0) ≐ one) ⟶
      dvd (pw (var 0) (inst2 (dworkPrimeExpBody E) (var 0) (Syn.shift (pairT x (pairT k m))))) (Syn.shift D)))
    (harch : Γ ⊢[PRAAx] lt D (pw two B_arch))
    (hexcess : Γ ⊢[PRAAx] le B_arch
      (ap2 (sumF (primeBlogWeightBody (dworkPrimeExpBody E))) P (pairT x (pairT k m)))) :
    Γ ⊢[PRAAx] Fm.bot :=
  contradiction_of_nonzero_det_and_prime_excess (dworkPrimeExpBody E) P (pairT x (pairT k m)) D B_arch
    hpos hdvd harch hexcess

end LeanProofs.IPRA.Algebra.DividedPowers.DworkSplittingValuation
