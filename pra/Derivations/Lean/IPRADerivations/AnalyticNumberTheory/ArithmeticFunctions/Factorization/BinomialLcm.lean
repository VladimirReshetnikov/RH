import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LcmUpto
import IPRADerivations.Combinatorics.CentralBinomial
import IPRADerivations.Core.BinderTactics

/-!
# The central binomial coefficient divides `lcm(1, …, 2n)`

Packet: `analytic-number-theory/von_mangoldt_totient_ipra_2026-11-15`, Theorem `thm:binomial-lcm`,
the divisibility chain `∏_{n<p^a≤2n} p ∣ C(2n, n) ∣ lcm(1, …, 2n)` (`binomial_lcm`).

* `dvd_of_val_le`: a divisibility criterion from valuations — if `1 ≤ a, b < N` and
  `v_p(a) ≤ v_p(b)` for every prime `p < N`, then `a ∣ b` (from `FactorVector.reconstruct`
  and the factorwise divisibility of `∏_{p<N} p^{v_p}`, `R_dvd`);
* `quo_two`: `⌊2k/q⌋ ∈ {2⌊k/q⌋, 2⌊k/q⌋ + 1}`;
* `binom_val`: Legendre's formula for `C(2k, k)`:
  `v_p(C(2k, k)) + 2 ∑_{j<2k} ⌊k/p^{j+1}⌋ = ∑_{j<2k} ⌊2k/p^{j+1}⌋`;
* `binom_val_le`: `v_p(C(2k, k)) ≤ v_p(lcm(1, …, 2k))`, since each term `⌊2k/q⌋ − 2⌊k/q⌋` is at most
  one and vanishes once `q = p^{j+1} > 2k`, i.e. for `j ≥ v_p(lcm(1, …, 2k))` (`lem:lcm-valuation`);
* `central_dvd_lcm`: `C(2k, k) ∣ lcm(1, …, 2k)`;
* `val_PE`: `v_q(∏_{i<M} i^{[i prime] E(i)}) = [q prime] E(q) [q < M]`;
* `window_dvd`: `∏_{n<p^a≤2n} p ∣ C(2n, n)`. For a prime `p` the only power that can lie in `(n, 2n]` is
  `p^e` with `e = v_p(lcm(1, …, 2n))` (the largest power `≤ 2n`), so the product is
  `Pw n = ∏_{p ≤ 2n} p^{[n < p^e]}`; when `n < p^e`, the Legendre term at `j = e − 1` is
  `⌊2n/p^e⌋ − 2⌊n/p^e⌋ ≥ 1` (`low_pt`, `binom_val_ge`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP isP_01 prime_of_isP isP_of_prime pw_pos' lt_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R fB f_zero f_one f_pos R_pos R_succ reconstruct subst_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (lcmu Inv lcm_valuation lcmu_pos pw_val_le_of_pos one_le_val_of_prime_le)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two congrSg)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_fact_factor)
open LeanProofs.IPRA.Combinatorics.Catalan (cb cb_fact)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (qB' qB'_at quo_small)
open LeanProofs.IPRA.Combinatorics.LegendreFact (legendre_fact ltB inst2_ltB count_lt shift_le_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Probability.Independence (sum_scale)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Divisibility from valuations -/

alias one_pos' := LeanProofs.IPRA.Common.one_pos

theorem f_dvd {i a b : PTm n} (h : Γ ⊢[PRAAx] isP i ≐ one ⟶ le (val i a) (val i b)) :
    Γ ⊢[PRAAx] dvd (pw i (isP i * val i a)) (pw i (isP i * val i b)) :=
  .orE (isP_01 i)
    ((congrAp2 remF (f_zero Prf.hyp0) (f_zero Prf.hyp0)).eqTrans (dvd_self' one_pos'))
    ((congrAp2 remF (f_one Prf.hyp0) (f_one Prf.hyp0)).eqTrans
      (Combinatorics.LegendreFact.pw_dvd_pw (p_pos (prime_two (prime_of_isP Prf.hyp0))) (Prf.impE h.wk Prf.hyp0)))

/-- `∏_{p<N} p^{v_p(a)} ∣ ∏_{p<N} p^{v_p(b)}` when `v_p(a) ≤ v_p(b)` for every prime `p < N`. -/
theorem R_dvd {a b N : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ isP (var 0) ≐ one ⟶
      le (val (var 0) (Syn.shift a)) (val (var 0) (Syn.shift b)))) :
    Γ ⊢[PRAAx] dvd (R N a) (R N b) := by
  let P : Fm PTm (n + 1) := dvd (R (var 0) (Syn.shift a)) (R (var 0) (Syn.shift b))
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simp only [P, subst_dvd, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact (congrAp2 remF (prod_zero _ _) (prod_zero _ _)).eqTrans (dvd_self' one_pos')
    · ipra_ind_simp [P, subst_dvd, subst_ap2, subst_repl_shift]
      ipra_enter [hin] with [hb := h.allOpen.wk]
      exact (congrAp2 remF (R_succ _ _) (R_succ _ _)).eqTrans
        (Smooth.dvd_mul_mul (R_pos _ _) (f_pos _ _) Prf.hyp1 (f_dvd (.impE hb Prf.hyp0)))
  simpa [P] using atBound

/-- If `1 ≤ a, b < N` and `v_p(a) ≤ v_p(b)` for every prime `p < N`, then `a ∣ b`. -/
theorem dvd_of_val_le {a b N : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hla : Γ ⊢[PRAAx] lt a N) (hlb : Γ ⊢[PRAAx] lt b N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ isP (var 0) ≐ one ⟶
      le (val (var 0) (Syn.shift a)) (val (var 0) (Syn.shift b)))) :
    Γ ⊢[PRAAx] dvd a b :=
  (congrAp2 remF (reconstruct hb hlb).eqSymm (reconstruct ha hla).eqSymm).eqTrans (R_dvd h)

/-- Positive numbers satisfy divisibility if their valuations are ordered at every prime. -/
theorem dvd_of_all_val_le {a b : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] Fm.all (isP (var 0) ≐ one ⟶
      le (val (var 0) (Syn.shift a)) (val (var 0) (Syn.shift b)))) :
    Γ ⊢[PRAAx] dvd a b :=
  dvd_of_val_le ha hb (Order.lt_succ_of_le (le_add_right a b)) (Order.lt_succ_of_le (le_add_left b a))
    (.allI (.impI h.allOpen.wk))

/-! ## Doubling a floor -/

private theorem quo_two_bounds {q k : PTm n} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] le (two * quo k q) (quo (two * k) q) ⋏ le (quo (two * k) q) (succ (two * quo k q)) := by
  refine .andI (Division.le_quo_of_mul_le hq ?_) (Order.le_of_lt_succ (Division.quo_lt_of_lt_mul hq ?_))
  · exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two (Division.mul_quo_le hq))
  · exact lt_congr (.eqRefl _) (by ipra_ring)
      (Order.mul_lt_mul_left (Common.one_le_succ one) (Division.lt_mul_succ_quo hq))

/-- `⌊2k/q⌋ = 2⌊k/q⌋` or `2⌊k/q⌋ + 1`. -/
theorem quo_two {q k : PTm n} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] (quo (two * k) q ≐ two * quo k q) ⋎ (quo (two * k) q ≐ succ (two * quo k q)) :=
  let b := quo_two_bounds (k := k) hq
  .orE (lt_or_eq_of_le b.andE₁) (.orI₂ (le_antisymm b.andE₂.wk Prf.hyp0)) (.orI₁ Prf.hyp0.eqSymm)

/-! ## Legendre's formula for `C(2k, k)` -/

/-- `⌊k/p^{j+1}⌋ = 0` for `j ≥ k`. -/
theorem qz {p k j : PTm n} (hp2 : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] le k j) :
    Γ ⊢[PRAAx] quo k (pw p (succ j)) ≐ zero :=
  quo_small (pw_pos' (p_pos hp2) _) (le_trans (Order.succ_le_succ hj) (le_of_lt (lt_pw hp2 (succ j))))

theorem binom_val {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (k : PTm n) :
    Γ ⊢[PRAAx] val p (cb k) + two * ap2 (sumF qB') (two * k) (pairT p k) ≐
      ap2 (sumF qB') (two * k) (pairT p (two * k)) := by
  have e : Γ ⊢[PRAAx] ap2 (sumF qB') (two * k) (pairT p k) ≐ ap2 (sumF qB') k (pairT p k) := by
    refine (congrAp2 (sumF qB') (by ipra_ring) (.eqRefl _)).eqTrans (sum_cut_add qB' k k _ (.allI ?_))
    rw [shift_pairT]
    exact (qB'_at _ _ _).eqTrans (qz (shift_le_two (prime_two hp)) (le_add_right _ _))
  have small := (legendre_fact hp k).eqTrans e.eqSymm
  exact ((legendre_fact hp (two * k)).eqSymm.eqTrans
    ((val_fact_factor hp (cb_fact k)).eqTrans
      ((congrAdd (congrAdd small small) (.eqRefl _)).eqTrans (by ipra_ring)))).eqSymm

/-! ## The upper valuation bound -/

/-- `⌊2k/p^{j+1}⌋`, over `0 = j`, `1 = ⟨⟨p, k⟩, e⟩`. -/
abbrev hB : PTm 2 := quo (two * sndT (fstT (var 1))) (pw (fstT (fstT (var 1))) (succ (var 0)))
/-- `2⌊k/p^{j+1}⌋ + [j < e]`. -/
abbrev gB : PTm 2 := two * quo (sndT (fstT (var 1))) (pw (fstT (fstT (var 1))) (succ (var 0))) +
  sg (monus (sndT (var 1)) (var 0))
/-- `2⌊k/p^{j+1}⌋`, over `0 = j`, `1 = ⟨p, k⟩`. -/
abbrev tB : PTm 2 := two * qB'

theorem pr_fst {p k e : PTm n} : Γ ⊢[PRAAx] fstT (fstT (pairT (pairT p k) e)) ≐ p :=
  Prf.fstE (fst_pair _ _)
theorem pr_snd {p k e : PTm n} : Γ ⊢[PRAAx] sndT (fstT (pairT (pairT p k) e)) ≐ k :=
  Prf.sndE (fst_pair _ _)

private theorem packed_quo {p k e j a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] quo a (pw (fstT (fstT (pairT (pairT p k) e))) (succ j)) ≐ quo b (pw p (succ j)) :=
  congrAp2 quoF h (Combinatorics.BinomialTheorem.congrPw pr_fst (.eqRefl _))

theorem hB_at (j p k e : PTm n) :
    Γ ⊢[PRAAx] inst2 hB j (pairT (pairT p k) e) ≐ quo (two * k) (pw p (succ j)) := by
  simpa [inst2] using packed_quo (p := p) (k := k) (e := e) (j := j) (congrMul (.eqRefl two) pr_snd)

theorem gB_at (j p k e : PTm n) :
    Γ ⊢[PRAAx] inst2 gB j (pairT (pairT p k) e) ≐ two * quo k (pw p (succ j)) + sg (monus e j) := by
  simpa [inst2] using congrAdd (congrMul (.eqRefl two) (packed_quo (p := p) (j := j) pr_snd))
    (congrSg (congrMonus (snd_pair (pairT p k) e) (.eqRefl j)))

theorem inst2_tB (j x : PTm n) : inst2 tB j x = two * inst2 qB' j x := by simp [inst2]

private theorem sum_quo_offset (body offset : PTm 2) (p k pack c : PTm n)
    (read : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (two * k)) ⟶
      (inst2 body (var 0) (Syn.shift pack) ≐ two * inst2 qB' (var 0) (Syn.shift (pairT p k)) +
        inst2 offset (var 0) (Syn.shift c)))) :
    Γ ⊢[PRAAx] ap2 (sumF body) (two * k) pack ≐
      two * ap2 (sumF qB') (two * k) (pairT p k) + ap2 (sumF offset) (two * k) c :=
  (FactorialLambda.sum_add2 tB offset body (x := pairT p k) (x' := c) (z := pack)
    (by simpa only [inst2_tB] using read)).eqTrans
    (congrAdd (sum_scale tB qB' (two * k) two (pairT p k) (pairT p k) (.allI (.impI (by
      rw [inst2_tB, show Syn.shift (two : PTm n) = two by simp [Syn.shift]]; exact .eqRefl _)))) (.eqRefl _))

/-- The termwise bound `⌊2k/p^{j+1}⌋ ≤ 2⌊k/p^{j+1}⌋ + [j < e]` for `e = v_p(lcm(1, …, 2k))`. -/
theorem term_le {p k j : PTm n} (hp2 : Γ ⊢[PRAAx] le two p) (hI2 : Γ ⊢[PRAAx] lt (two * k) (pw p (succ (val p (lcmu (two * k)))))) :
    Γ ⊢[PRAAx] le (quo (two * k) (pw p (succ j))) (two * quo k (pw p (succ j)) + sg (monus (val p (lcmu (two * k))) j)) :=
  let qpos := pw_pos' (p_pos hp2) (succ j)
  .orE (lt_or_le j (val p (lcmu (two * k))))
    (le_congr (.eqRefl _) ((succ_eq_add_one _).eqTrans (congrAdd (.eqRefl _) (sg_lt Prf.hyp0).eqSymm))
      (Prf.andE₂ (quo_two_bounds qpos.wk)))
    (le_congr (quo_small qpos.wk (le_trans hI2.wk (PowerCleared.pw_le_exp (p_pos hp2).wk (Order.succ_le_succ Prf.hyp0)))).eqSymm
      (.eqRefl _) (zero_le _))

/-- `v_p(lcm(1, …, 2k)) ≤ 2k`. -/
theorem e_le {p k : PTm n} (hp2 : Γ ⊢[PRAAx] le two p)
    (hI1 : Γ ⊢[PRAAx] le (sg (val p (lcmu (two * k))) * pw p (val p (lcmu (two * k)))) (two * k)) :
    Γ ⊢[PRAAx] le (val p (lcmu (two * k))) (two * k) :=
  .orE (zero_or_succ (val p (lcmu (two * k)))) (le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _))
    (le_trans (le_of_lt (lt_pw hp2.wk _))
      (le_congr ((congrMul ((congrSg Prf.hyp0).eqTrans (sg_succ _)) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _) hI1.wk))

/-- `v_p(C(2k, k)) ≤ v_p(lcm(1, …, 2k))`. -/
theorem binom_val_le {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (k : PTm n) :
    Γ ⊢[PRAAx] le (val p (cb k)) (val p (lcmu (two * k))) := by
  have hp2 := prime_two hp
  have I := lcm_valuation hp (two * k)
  have hs : Syn.shift (val p (lcmu (two * k))) = val (Syn.shift p) (lcmu (two * Syn.shift k)) := by simp [Syn.shift]
  have I2' : Γ.map Fm.shift ⊢[PRAAx] lt (two * Syn.shift k) (pw (Syn.shift p) (succ (val (Syn.shift p) (lcmu (two * Syn.shift k))))) := by
    simpa [Fm.shift, subst_lt, Syn.shift] using I.andE₂.shift
  let e := val p (lcmu (two * k))
  let pack := pairT (pairT p k) e
  have sl := sum_le_params qB' gB (pairT p (two * k)) pack (two * k) (.allI (.impI (by
    rw [shift_pairT, shift_pairT, show Syn.shift (two * k) = two * Syn.shift k by simp [Syn.shift]]
    simp only [e, shift_pairT, hs]
    exact le_congr (qB'_at _ _ _).eqSymm (gB_at _ _ _ _).eqSymm (term_le (shift_le_two hp2).wk I2'.wk))))
  have cG := sum_quo_offset (Γ := Γ) gB ltB p k pack e (.allI (.impI (by
    simp only [pack, e, shift_pairT, hs, inst2_ltB]
    exact (gB_at _ _ _ _).eqTrans (congrAdd (congrMul (.eqRefl _) (qB'_at _ _ _).eqSymm) (.eqRefl _)))))
  exact le_of_add_le_add_right (c := two * ap2 (sumF qB') (two * k) (pairT p k))
    (le_congr (binom_val hp k).eqSymm
      (cG.eqTrans ((congrAdd (.eqRefl _) (count_lt (Γ := Γ) (e_le hp2 I.andE₁))).eqTrans (add_comm _ _))) sl)

/-- `thm:binomial-lcm`, right divisibility: `C(2k, k) ∣ lcm(1, …, 2k)`. -/
theorem central_dvd_lcm (k : PTm n) : Γ ⊢[PRAAx] dvd (cb k) (lcmu (two * k)) := by
  refine dvd_of_all_val_le (BinomialThree.pos_of_one_le (Combinatorics.CentralBinomial.central_pos k))
    (lcmu_pos (two * k)) (.allI (.impI ?_))
  rw [show Syn.shift (cb k) = cb (Syn.shift k) by simp [Syn.shift],
    show Syn.shift (lcmu (two * k)) = lcmu (two * Syn.shift k) by simp [Syn.shift]]
  exact binom_val_le (prime_of_isP Prf.hyp0) _

/-! ## The prime product of the window `(n, 2n]` -/

section Window

open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrIsP congrVal zero_mul_l congrEqb')
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerMangoldt (val_pw_prime)

/-- `[i prime] E(i, x)`, over `0 = i`, `1 = x`. -/
abbrev XE (E : PTm 2) : PTm 2 := isP (var 0) * E
/-- `i^{[i prime] E(i, x)}`. -/
abbrev PE (E : PTm 2) : PTm 2 := pw (var 0) (XE E)

theorem inst2_XE (E : PTm 2) (i x : PTm n) : inst2 (XE E) i x = isP i * inst2 E i x := by
  simp [inst2, XE]
theorem inst2_PE (E : PTm 2) (i x : PTm n) : inst2 (PE E) i x = pw i (inst2 (XE E) i x) := by
  simp [inst2]

theorem PE_pos (E : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (PE E)) M x ≐ succ (pred (ap2 (prodF (PE E)) M x)) :=
  prod_pos_bounded _ _ _ (.allI (.impI (by rw [inst2_PE, inst2_XE]; exact f_pos _ _)))

/-- `v_q(i^{[i prime] e}) = [i prime] e [i = q]` for a prime `q`. -/
theorem vf_at {q : PTm n} (hq : Γ ⊢[PRAAx] prime q) (i e : PTm n) :
    Γ ⊢[PRAAx] val q (pw i (isP i * e)) ≐ (isP i * e) * eqb i q :=
  .orE (isP_01 i)
    (((congrVal (.eqRefl _) (f_zero Prf.hyp0)).eqTrans (ValuationMul.val_one (prime_two hq).wk)).eqTrans
      (zero_mul_l (zero_mul_l Prf.hyp0 _) _).eqSymm)
    (((congrVal (.eqRefl _) (f_one Prf.hyp0)).eqTrans (val_pw_prime hq.wk (prime_of_isP Prf.hyp0) e)).eqTrans
      (congrMul ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)).eqSymm)

/-- `v_q(∏_{i<M} i^{[i prime] E(i)}) = [q prime] E(q) [q < M]`. -/
abbrev vpF (E : PTm 2) (q x M : PTm n) : Fm PTm n :=
  val q (ap2 (prodF (PE E)) M x) ≐ inst2 (XE E) q x * sg (monus M q)

theorem subst_vpF {m : ℕ} (E : PTm 2) (σ : Fin n → PTm m) (q x M : PTm n) :
    (vpF E q x M).subst σ = vpF E (Syn.subst σ q) (Syn.subst σ x) (Syn.subst σ M) := by
  simp [vpF]

/-- `v_q(∏_{i<M} i^{[i prime] E(i)}) = [q prime] E(q) [q < M]` for a prime `q`. -/
theorem val_PE {q : PTm n} (hq : Γ ⊢[PRAAx] prime q) (E : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] val q (ap2 (prodF (PE E)) M x) ≐ inst2 (XE E) q x * sg (monus M q) := by
  have hall : Γ ⊢[PRAAx] Fm.all (val (Syn.shift q) (ap2 (prodF (PE E)) (var 0) (Syn.shift x)) ≐
      dS (XE E) (var 0) (Syn.shift q) (Syn.shift x)) := by
    ipra_qfind [dS, subst_ap2, subst_pairT]
    · exact ((congrVal (.eqRefl _) (prod_zero _ _)).eqTrans (ValuationMul.val_one (prime_two hq))).eqTrans
        (sum_zero _ _).eqSymm
    · refine ((congrVal (.eqRefl _) (by simpa only [inst2_PE, inst2_XE] using
          Probability.ProductReplacement.prod_succ' (PE E) (var 0) (Syn.shift x))).eqTrans
        (val_mul (Fermat.prime_shift hq).wk (PE_pos _ _ _) (f_pos _ _))).eqTrans
        ((congrAdd Prf.hyp0 ((vf_at (Fermat.prime_shift hq).wk (var 0) (inst2 E (var 0) (Syn.shift x))).eqTrans
          ((mul_comm _ _).eqTrans (congrMul (congrMonus (.eqRefl _) (add_comm _ _)) (.eqRefl _))))).eqTrans ?_)
      rw [← inst2_XE]
      exact (dS_succ (XE E) _ _ _).eqSymm
  exact (by simpa [dS, subst_ap2, subst_pairT] using Prf.allE M hall :
      Γ ⊢[PRAAx] val q (ap2 (prodF (PE E)) M x) ≐ dS (XE E) M q x).eqTrans
    (.orE (lt_or_le q M)
      ((sum_delta (XE E) Prf.hyp0).eqTrans (((congrMul (.eqRefl _) (sg_lt Prf.hyp0)).eqTrans (Common.mul_one_right _)).eqSymm))
      ((sum_delta_zero (XE E) Prf.hyp0).eqTrans (mul_eq_zero_of_right (sg_le Prf.hyp0)).eqSymm))

/-- `[k < i^{v_i(lcm(1, …, 2k))}]`, over `0 = i`, `1 = k`: the only power of `i` that can lie in
`(k, 2k]` is `i^{v_i(lcm(1, …, 2k))}`, the largest one `≤ 2k`. -/
abbrev cB : PTm 2 := sg (monus (pw (var 0) (val (var 0) (lcmu (two * var 1)))) (var 1))

theorem inst2_cB (i k : PTm n) : inst2 cB i k = sg (monus (pw i (val i (lcmu (two * k)))) k) := by
  simp [inst2]

/-- `∏_{n < p^a ≤ 2n} p = ∏_{p ≤ 2n prime} p^{[n < p^{e_p}]}` with `e_p = v_p(lcm(1, …, 2n))`. -/
abbrev Pw (k : PTm n) : PTm n := ap2 (prodF (PE cB)) (succ (two * k)) k

/-- `2⌊k/q⌋ + [c = j]`, over `0 = j`, `1 = ⟨⟨q, k⟩, c⟩`. -/
abbrev g2B : PTm 2 := two * quo (sndT (fstT (var 1))) (pw (fstT (fstT (var 1))) (succ (var 0))) +
  eqb (sndT (var 1)) (var 0)

theorem g2B_at (j p k c : PTm n) :
    Γ ⊢[PRAAx] inst2 g2B j (pairT (pairT p k) c) ≐ two * quo k (pw p (succ j)) + eqb c j := by
  simpa [inst2] using congrAdd (congrMul (.eqRefl two) (packed_quo (p := p) (j := j) pr_snd))
    (congrEqb' (snd_pair (pairT p k) c) (.eqRefl j))

/-- The pointwise lower bound `2⌊k/q^{j+1}⌋ + [V − 1 = j] ≤ ⌊2k/q^{j+1}⌋` when `k < q^V ≤ 2k`, `V ≥ 1`. -/
theorem low_pt {q k j V : PTm n} (hq2 : Γ ⊢[PRAAx] le two q) (ep : Γ ⊢[PRAAx] V ≐ succ (pred V))
    (hk : Γ ⊢[PRAAx] lt k (pw q V)) (pe : Γ ⊢[PRAAx] le (pw q V) (two * k)) :
    Γ ⊢[PRAAx] le (two * quo k (pw q (succ j)) + eqb (pred V) j) (quo (two * k) (pw q (succ j))) := by
  have qV := pw_pos' (p_pos hq2) V
  refine .orE (eq_or_ne (pred V) j) ?_
    (le_congr ((congrAdd (.eqRefl _) (eqb_of_ne Prf.hyp0)).eqTrans (add_zero _)).eqSymm (.eqRefl _)
      (Prf.andE₁ (quo_two_bounds (pw_pos' (p_pos hq2) (succ j)).wk)))
  have ej : ((pred V ≐ j) :: Γ) ⊢[PRAAx] pw q (succ j) ≐ pw q V :=
    Combinatorics.BinomialTheorem.congrPw (.eqRefl _) ((congrSucc Prf.hyp0.eqSymm).eqTrans ep.wk.eqSymm)
  exact le_congr ((congrAdd (mul_eq_zero_of_right ((congrAp2 quoF (.eqRefl _) ej).eqTrans (quo_small qV.wk hk.wk)))
      (eqb_of_eq Prf.hyp0)).eqTrans (zero_add _)).eqSymm (.eqRefl _)
    (le_congr (.eqRefl _) (congrAp2 quoF (.eqRefl _) ej).eqSymm
      (SumReindex.le_quo_of_mul_le qV.wk (le_congr (EulerDomination.mul_one' _).eqSymm (.eqRefl _) pe.wk)))

/-- `[k < q^e] ≤ v_q(C(2k, k))` for a prime `q ≤ 2k`, `e = v_q(lcm(1, …, 2k))`: at `j = e − 1` the
term `⌊2k/q^e⌋ − 2⌊k/q^e⌋` is at least one. -/
theorem binom_val_ge {q k : PTm n} (hq : Γ ⊢[PRAAx] prime q) (hqk : Γ ⊢[PRAAx] le q (two * k)) :
    Γ ⊢[PRAAx] le (sg (monus (pw q (val q (lcmu (two * k)))) k)) (val q (cb k)) := by
  have hq2 := prime_two hq
  refine .orE (lt_or_le k (pw q (val q (lcmu (two * k))))) ?_
    (le_congr (sg_le Prf.hyp0).eqSymm (.eqRefl _) (zero_le _))
  let C : List (Fm PTm n) := lt k (pw q (val q (lcmu (two * k)))) :: Γ
  have hk : C ⊢[PRAAx] lt k (pw q (val q (lcmu (two * k)))) := Prf.hyp0
  have epos := Common.pos_of_one_le (one_le_val_of_prime_le hq.wk hqk.wk : C ⊢[PRAAx] _)
  have pe : C ⊢[PRAAx] le (pw q (val q (lcmu (two * k)))) (two * k) := pw_val_le_of_pos hq.wk epos
  have eL := e_le (Γ := C) hq2.wk (Prf.andE₁ (lcm_valuation hq (two * k))).wk
  let index := pred (val q (lcmu (two * k)))
  let x : PTm n := pairT (pairT q k) index
  have hsx : Syn.shift x = pairT (pairT (Syn.shift q) (Syn.shift k)) (pred (val (Syn.shift q) (lcmu (two * Syn.shift k)))) := by
    simp [x, index, Syn.shift]
  have hk' : C.map Fm.shift ⊢[PRAAx] lt (Syn.shift k) (pw (Syn.shift q) (val (Syn.shift q) (lcmu (two * Syn.shift k)))) := by
    simpa [Fm.shift, subst_lt, Syn.shift] using hk.shift
  have pe' : C.map Fm.shift ⊢[PRAAx] le (pw (Syn.shift q) (val (Syn.shift q) (lcmu (two * Syn.shift k)))) (two * Syn.shift k) := by
    simpa [Fm.shift, subst_le, Syn.shift] using pe.shift
  have ep' : C.map Fm.shift ⊢[PRAAx] val (Syn.shift q) (lcmu (two * Syn.shift k)) ≐
      succ (pred (val (Syn.shift q) (lcmu (two * Syn.shift k)))) := by
    simpa [Syn.shift] using MobiusBounds.shift_pos epos
  have sl := sum_le_params g2B qB' x (pairT q (two * k)) (two * k) (.allI (.impI (by
    rw [hsx, shift_pairT, show Syn.shift (two * k) = two * Syn.shift k by simp [Syn.shift]]
    exact le_congr (g2B_at _ _ _ _).eqSymm (qB'_at _ _ _).eqSymm
      (low_pt (shift_le_two hq2).wk.wk ep'.wk hk'.wk pe'.wk))))
  have cG := sum_quo_offset (Γ := C) g2B (dB (one : PTm 2)) q k x (pairT index zero) (.allI (.impI (by
    have hi : Syn.shift index = pred (val (Syn.shift q) (lcmu (two * Syn.shift k))) := by simp [index, Syn.shift]
    simp only [hsx, shift_pairT, inst2_dB, Combinatorics.LegendreFact.inst2_one2, hi]
    exact (g2B_at _ _ _ _).eqTrans (congrAdd (congrMul (.eqRefl _) (qB'_at _ _ _).eqSymm)
      ((Common.mul_one_right' _).eqTrans (congrMul (congrEqb' (fst_pair _ _).eqSymm (.eqRefl _)) (.eqRefl _)))))))
  have cD : C ⊢[PRAAx] ap2 (sumF (dB (one : PTm 2))) (two * k) (pairT index zero) ≐ one := by
    refine (sum_delta (one : PTm 2) (le_congr epos (.eqRefl _) eL)).eqTrans ?_
    rw [Combinatorics.LegendreFact.inst2_one2]; exact .eqRefl _
  exact le_congr (sg_lt hk).eqSymm (.eqRefl _)
    (le_of_add_le_add_right (c := two * ap2 (sumF qB') (two * k) (pairT q k))
      (le_congr (cG.eqTrans ((congrAdd (.eqRefl _) cD).eqTrans (add_comm _ _))) (binom_val hq.wk k).eqSymm sl))

/-- `thm:binomial-lcm`, left divisibility: `∏_{n < p^a ≤ 2n} p ∣ C(2n, n)`. -/
theorem window_dvd (k : PTm n) : Γ ⊢[PRAAx] dvd (Pw k) (cb k) := by
  refine dvd_of_all_val_le (PE_pos cB (succ (two * k)) k)
    (BinomialThree.pos_of_one_le (Combinatorics.CentralBinomial.central_pos k)) (.allI (.impI ?_))
  rw [show Syn.shift (Pw k) = Pw (Syn.shift k) by simp [Syn.shift],
    show Syn.shift (cb k) = cb (Syn.shift k) by simp [Syn.shift]]
  have hv : ((isP (var 0) ≐ one) :: Γ.map Fm.shift) ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have vp := val_PE hv cB (succ (two * Syn.shift k)) (Syn.shift k)
  rw [inst2_XE, inst2_cB] at vp
  have read := vp.eqTrans (congrMul ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _))
  exact .orE (lt_or_le (var 0) (succ (two * Syn.shift k)))
    (le_congr (read.wk.eqTrans ((congrMul (.eqRefl _) (sg_lt Prf.hyp0)).eqTrans (Common.mul_one_right _))).eqSymm
      (.eqRefl _) (binom_val_ge hv.wk (Order.le_of_lt_succ Prf.hyp0)))
    (le_congr (read.wk.eqTrans (mul_eq_zero_of_right (sg_le Prf.hyp0))).eqSymm (.eqRefl _) (zero_le _))

/-- `thm:binomial-lcm`: `∏_{n < p^a ≤ 2n} p ∣ C(2n, n) ∣ lcm(1, …, 2n)`. -/
theorem binomial_lcm (k : PTm n) : Γ ⊢[PRAAx] dvd (Pw k) (cb k) ⋏ dvd (cb k) (lcmu (two * k)) :=
  .andI (window_dvd k) (central_dvd_lcm k)

end Window

end LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm

export_ipra AnalyticNumberTheory.BinomialLcm (PE_pos central_dvd_lcm dvd_of_val_le inst2_PE inst2_XE val_PE)
