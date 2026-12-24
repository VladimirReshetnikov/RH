import IPRADerivations.Algebra.DividedPowers.DworkSplittingValuation

/-!
# Dyadic Binomial Legendre Transform and Power-Sensor Activation Inequalities

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of the
universal dyadic Legendre transform of binomial entropy and the activation inequality for powers
(OpenAI ERH preprint, Dec 11, 2026, `main.tex` Section 9, lines 5960–6226,
Theorem `\ref{r:activation}` and Corollary `\ref{r:surplus}`):

1. **Section 1 — Universal Dyadic Binomial Legendre Transform (`main.tex` eq. `(r:pay)`)**:
   - `succ_le_two_pow`: `m + 1 ≤ 2^m`.
   - `binom_pos_of_le`: `1 ≤ binom L K` for `K ≤ L`.
   - `blog_lt_of_pos_lt_pw` and `blog_one_eq_zero`: floor binary-log upper bounds.
   - `blog_binom_lt_of_three_mul_lt`: contrapositive of `stepanov_binomial_degree_fraction`.
   - `dyadic_binomial_legendre`: for every `K ≤ L` and every `R`,
     `2^R · blog(binom L K) ≤ 2^R · (R · K) + 3 · L`.
   - `binom_le_two_pow` and `blog_binom_le_self`: `binom L K ≤ 2^L` and `blog(binom L K) ≤ L`.

2. **Section 2 — Single-Sensor Activation & Exponential Degree Decay (`main.tex` §9.3)**:
   - `sensor_activation_gain_cost` (dyadic counterpart of eq. `(r:gaincost)`):
     `2^R · (a · K) ≤ 2^R · U + 3 · D_f`.
   - `sensor_activation_half_surplus` (dyadic counterpart of eq. `(r:consequence)`):
     `2^r · (r · K) ≤ 2^r · U + 3 · D_f` under `h_z + 2 r ≤ Γ_W`.
   - `sensor_pressure_increment_single`:
     `2^r · (r · B) ≤ P_W · (2^r · U + 3 · D_f)`.

3. **Section 3 — Multi-Sensor Summed Activation & Pressure Increment**:
   - `sensorEntropyBody`, `sensorGainTermBody`, `sensorHeightEntropyBody`.
   - `dyadic_binomial_legendre_sum`: summed Legendre transform over `i < S`.
   - `multi_sensor_activation_gain_cost`, `multi_sensor_half_surplus`,
     `multi_sensor_pressure_increment`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Combinatorics.BinomialLegendreActivation

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog pw_blog_le lt_blog_all)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq binom_zero')
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (tBody inst2_t binomial_at)
open LeanProofs.IPRA.Algebra.DividedPowers.DworkSplittingValuation
  (stepanov_binomial_degree_fraction)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (logCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_pw_local {k m : ℕ} (σ : Fin k → PTm m) (b e : PTm k) :
    Syn.subst σ (pw b e) = pw (Syn.subst σ b) (Syn.subst σ e) := by
  simp only [pw, subst_ap2]

private theorem subst_blog_local {k m : ℕ} (σ : Fin k → PTm m) (x : PTm k) :
    Syn.subst σ (blog x) = blog (Syn.subst σ x) := by
  simp only [blog, subst_ap1]

private theorem congrPw {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pw a b ≐ pw a' b' :=
  congrAp2 powF hb ha

private theorem congrBlog {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] blog a ≐ blog a' :=
  congrAp1 logCode h

private theorem congrBinom' {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] binom a b ≐ binom a' b' :=
  Combinatorics.BinomialTheorem.congrBinom ha hb

private theorem subst_inst2_body {m : ℕ} (σ : Fin n → PTm m) (body : PTm 2) (i x : PTm n) :
    Syn.subst σ (inst2 body i x) = inst2 body (Syn.subst σ i) (Syn.subst σ x) := by
  unfold inst2
  rw [Syn.subst_subst]
  congr 1
  funext j
  fin_cases j <;> simp

private theorem subst_binom_local {k m : ℕ} (σ : Fin k → PTm m) (a b : PTm k) :
    Syn.subst σ (binom a b) = binom (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [binom, bden, subst_ap2, PTm.subst_mul, PTm.subst_monus, ConciseIPRA.PTm.subst_zero]

private theorem succ_eq_add_one (a : PTm n) : Γ ⊢[PRAAx] succ a ≐ a + one :=
  ((add_succ a zero).eqTrans (congrSucc (add_zero a))).eqSymm

private theorem add_one_eq_succ (a : PTm n) : Γ ⊢[PRAAx] a + one ≐ succ a :=
  (succ_eq_add_one a).eqSymm

private theorem shift_le_two {a : PTm n} (h : Γ ⊢[PRAAx] le two a) :
    Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift a) := by
  simpa only [le, Fm.shift, Syn.shift, two, one, Fm.subst_eq, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.shift h

private theorem succ_le_succ_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (succ a) (succ b) :=
  le_congr (add_one_eq_succ a) (add_one_eq_succ b) (add_le_add_right one h)

private theorem allE_shift {φ : Fm PTm (n + 1)} (h : Γ ⊢[PRAAx] φ.all) :
    Γ.map Fm.shift ⊢[PRAAx] φ := by
  have h1 := Prf.allE (var 0) (Prf.shift h)
  have hid : (fun i : Fin (n + 1) =>
      Syn.subst (Syn.inst (var 0 : PTm (n + 1))) (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) =
      (var : Fin (n + 1) → PTm (n + 1)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Syn.up, Syn.inst]
    | succ j => simp [Syn.up, Syn.inst]
  have heq : (φ.subst (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))))).subst
      (Syn.inst (var 0 : PTm (n + 1))) = φ := by
    rw [Fm.subst_subst, hid, Fm.subst_id]
  exact heq ▸ h1

/-! ## Section 1: Universal Dyadic Binomial Legendre Transform -/

/-- Elementary exponential growth: `m + 1 ≤ 2^m` for every `m`. -/
theorem succ_le_two_pow (m : PTm n) : Γ ⊢[PRAAx] le (succ m) (pw two m) := by
  let P : Fm PTm (n + 1) := le (succ (var 0)) (pw two (var 0))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst m) := by
    refine qfIndUpTo m trivial ?_ ?_
    · simp only [P, le, two, one, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero]
      exact le_congr (.eqRefl one) (pw_zero two).eqSymm (le_refl one)
    · simp only [P, le, two, one, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift m) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] le (succ (var 0)) (pw two (var 0)) := Prf.hyp1
      have h1 : Δ ⊢[PRAAx] le one (pw two (var 0)) := pw_one_le Common.one_le_two (var 0)
      have hsum : Δ ⊢[PRAAx] le (succ (var 0) + one) (pw two (var 0) + pw two (var 0)) :=
        Common.add_le_add ih h1
      have hrhs : Δ ⊢[PRAAx] pw two (var 0) + pw two (var 0) ≐ pw two (succ (var 0)) :=
        (by ipra_ring : Δ ⊢[PRAAx] _ ≐ pw two (var 0) * two).eqTrans (pw_succ two (var 0)).eqSymm
      exact le_congr (add_one_eq_succ (succ (var 0))) hrhs hsum
  simpa only [P, le, two, one, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero] using main

/-- Every binomial coefficient with `K ≤ L` is positive (`1 ≤ binom L K`). -/
theorem binom_pos_of_le {L K : PTm n} (h : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] le one (binom L K) := by
  refine .orE (zero_or_succ (binom L K)) ?_ (Common.one_le_of_pos Prf.hyp0)
  let Δ0 : List (Fm PTm n) := (binom L K ≐ zero) :: Γ
  have hfz : Δ0 ⊢[PRAAx] fact L ≐ zero :=
    (binom_eq h.wk).eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))
  exact .botE _ (succ_ne_zero ((fact_pos L).eqSymm.eqTrans hfz))

/-- Strict binary-log upper bound for positive integers: `1 ≤ x < 2^E` implies `blog x < E`. -/
theorem blog_lt_of_pos_lt_pw {x E : PTm n}
    (hx : Γ ⊢[PRAAx] le one x) (hlt : Γ ⊢[PRAAx] lt x (pw two E)) :
    Γ ⊢[PRAAx] lt (blog x) E := by
  refine .orE (lt_or_le (blog x) E) Prf.hyp0 ?_
  let Δ : List (Fm PTm n) := le E (blog x) :: Γ
  have hle : Δ ⊢[PRAAx] le (pw two E) x :=
    le_trans (pw_le_pw_exp Common.one_le_two Prf.hyp0) (pw_blog_le hx.wk)
  exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hlt.wk hle))

/-- `blog 1 = 0`. -/
theorem blog_one_eq_zero : Γ ⊢[PRAAx] blog one ≐ zero := by
  have hlt1 : Γ ⊢[PRAAx] lt one (pw two one) :=
    lt_congr (.eqRefl one) (pw_one two).eqSymm (le_refl two)
  have hblog : Γ ⊢[PRAAx] lt (blog one) one := blog_lt_of_pos_lt_pw (le_refl one) hlt1
  refine .orE (zero_or_succ (blog one)) Prf.hyp0 ?_
  let Δs : List (Fm PTm n) := (blog one ≐ succ (pred (blog one))) :: Γ
  have h1 : Δs ⊢[PRAAx] le one (blog one) := Common.one_le_of_pos Prf.hyp0
  have h2 : Δs ⊢[PRAAx] le two one := le_trans (succ_le_succ_of_le h1) hblog.wk
  exact .botE _ (lt_irrefl _ _ h2)

/-- Contrapositive of `stepanov_binomial_degree_fraction`:
if `1 ≤ K ≤ L` and `3 · L < K · 2^R`, then `blog(binom L K) < K · R`. -/
theorem blog_binom_lt_of_three_mul_lt {L K R : PTm n}
    (hK1 : Γ ⊢[PRAAx] le one K) (hKL : Γ ⊢[PRAAx] le K L)
    (hgt : Γ ⊢[PRAAx] lt (num 3 * L) (K * pw two R)) :
    Γ ⊢[PRAAx] lt (blog (binom L K)) (K * R) := by
  refine .orE (lt_or_le (blog (binom L K)) (K * R)) Prf.hyp0 ?_
  let Δ : List (Fm PTm n) := le (K * R) (blog (binom L K)) :: Γ
  have hbin : Δ ⊢[PRAAx] le (pw two (K * R)) (binom L K) :=
    le_trans (pw_le_pw_exp Common.one_le_two Prf.hyp0) (pw_blog_le (binom_pos_of_le hKL.wk))
  have hle : Δ ⊢[PRAAx] le (K * pw two R) (num 3 * L) :=
    stepanov_binomial_degree_fraction hK1.wk hKL.wk hbin
  exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hgt.wk hle))

/-- **Universal Dyadic Binomial Legendre Transform (`main.tex` eq. `(r:pay)`)**:
for every `0 ≤ K ≤ L` and every `R`,
`2^R · blog(binom L K) ≤ 2^R · (R · K) + 3 · L`. -/
theorem dyadic_binomial_legendre {L K R : PTm n} (hKL : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] le (pw two R * blog (binom L K)) (pw two R * (R * K) + num 3 * L) := by
  refine .orE (zero_or_succ K) ?_ ?_
  · let Δ0 : List (Fm PTm n) := (K ≐ zero) :: Γ
    have hb : Δ0 ⊢[PRAAx] binom L K ≐ one :=
      (congrBinom' (.eqRefl L) Prf.hyp0).eqTrans (binom_zero' L)
    have hbl : Δ0 ⊢[PRAAx] blog (binom L K) ≐ zero := (congrBlog hb).eqTrans blog_one_eq_zero
    exact le_congr ((congrMul (.eqRefl _) hbl).eqTrans (mul_zero _)).eqSymm (.eqRefl _) (zero_le _)
  · let Δ1 : List (Fm PTm n) := (K ≐ succ (pred K)) :: Γ
    have hK1 : Δ1 ⊢[PRAAx] le one K := Common.one_le_of_pos Prf.hyp0
    refine .orE (lt_or_le (num 3 * L) (K * pw two R)) ?_ ?_
    · let Δa : List (Fm PTm n) := lt (num 3 * L) (K * pw two R) :: Δ1
      have hbl : Δa ⊢[PRAAx] le (blog (binom L K)) (R * K) :=
        le_congr (.eqRefl _) (mul_comm K R)
          (le_of_lt (blog_binom_lt_of_three_mul_lt hK1.wk hKL.wk.wk Prf.hyp0))
      exact le_trans (mul_le_mul_left (pw two R) hbl) (le_add_right _ (num 3 * L))
    · let Δb : List (Fm PTm n) := le (K * pw two R) (num 3 * L) :: Δ1
      let d := K * pw two R
      let q := quo (num 3 * L) d
      let rm := rem (num 3 * L) d
      have hd1 : Δb ⊢[PRAAx] le one d :=
        Common.one_le_mul _ _ hK1.wk (pw_one_le Common.one_le_two R)
      have hdm : Δb ⊢[PRAAx] num 3 * L ≐ d * q + rm :=
        (div_mod_at (x := num 3 * L) (Common.pos_of_one_le hd1)).andE₁
      have hrm : Δb ⊢[PRAAx] lt rm d :=
        (div_mod_at (x := num 3 * L) (Common.pos_of_one_le hd1)).andE₂
      have hq1 : Δb ⊢[PRAAx] le one q := by
        refine .orE (zero_or_succ q) ?_ (Common.one_le_of_pos Prf.hyp0)
        let Δq0 : List (Fm PTm n) := (q ≐ zero) :: Δb
        have h3eq : Δq0 ⊢[PRAAx] num 3 * L ≐ rm :=
          hdm.wk.eqTrans ((congrAdd ((congrMul (.eqRefl d) Prf.hyp0).eqTrans (mul_zero d))
            (.eqRefl rm)).eqTrans (zero_add rm))
        have hlt3 : Δq0 ⊢[PRAAx] lt (num 3 * L) (num 3 * L) :=
          lt_of_lt_of_le (lt_congr h3eq.eqSymm (.eqRefl d) hrm.wk)
            (Prf.hyp0 : Δb ⊢[PRAAx] le d (num 3 * L)).wk
        exact .botE _ (lt_irrefl _ _ hlt3)
      let m := blog q
      have hlow_m : Δb ⊢[PRAAx] le (K * pw two (R + m)) (num 3 * L) := by
        have h1 : Δb ⊢[PRAAx] K * pw two (R + m) ≐ d * pw two m :=
          (congrMul (.eqRefl K) (pw_add two R m)).eqTrans (mul_assoc K (pw two R) (pw two m)).eqSymm
        have h2 : Δb ⊢[PRAAx] le (d * pw two m) (d * q) :=
          mul_le_mul_left d (pw_blog_le hq1)
        exact le_congr h1.eqSymm hdm.eqSymm (le_trans h2 (le_add_right _ rm))
      have hhi_m : Δb ⊢[PRAAx] lt (num 3 * L) (K * pw two (R + succ m)) := by
        have hqs : Δb ⊢[PRAAx] le (succ q) (pw two (succ m)) := lt_blog_all q
        have hlt_q : Δb ⊢[PRAAx] lt (d * q + rm) (d * q + d) :=
          le_congr (add_succ (d * q) rm) (.eqRefl _) (add_le_add_left (d * q) hrm)
        have hstep1 : Δb ⊢[PRAAx] d * q + d ≐ d * succ q :=
          (congrAdd (.eqRefl _) (Common.mul_one_right d).eqSymm).eqTrans
            ((by ipra_ring : Δb ⊢[PRAAx] _ ≐ d * (q + one)).eqTrans
              (congrMul (.eqRefl d) (add_one_eq_succ q)))
        have hstep2 : Δb ⊢[PRAAx] le (d * succ q) (K * pw two (R + succ m)) :=
          le_congr (.eqRefl _)
            ((congrMul (.eqRefl K) (pw_add two R (succ m))).eqTrans
              (mul_assoc K (pw two R) (pw two (succ m))).eqSymm).eqSymm
            (mul_le_mul_left d hqs)
        exact lt_of_lt_of_le (lt_congr hdm.eqSymm hstep1 hlt_q) hstep2
      have hbl : Δb ⊢[PRAAx] le (blog (binom L K)) (K * (R + succ m)) :=
        le_of_lt (blog_binom_lt_of_three_mul_lt hK1.wk hKL.wk.wk hhi_m)
      have hmul := mul_le_mul_left (pw two R) hbl
      have hexp : Δb ⊢[PRAAx] pw two R * (K * (R + succ m)) ≐
          pw two R * (R * K) + pw two R * (K * succ m) := by ipra_ring
      have htail : Δb ⊢[PRAAx] le (pw two R * (K * succ m)) (num 3 * L) := by
        have ht1 : Δb ⊢[PRAAx] le (pw two R * (K * succ m)) (pw two R * (K * pw two m)) :=
          mul_le_mul_left (pw two R) (mul_le_mul_left K (succ_le_two_pow m))
        have ht2 : Δb ⊢[PRAAx] pw two R * (K * pw two m) ≐ K * pw two (R + m) :=
          (by ipra_ring : Δb ⊢[PRAAx] _ ≐ K * (pw two R * pw two m)).eqTrans
            (congrMul (.eqRefl K) (pw_add two R m).eqSymm)
        exact le_trans (le_congr (.eqRefl _) ht2 ht1) hlow_m
      exact le_trans (le_congr (.eqRefl _) hexp hmul) (add_le_add_left _ htail)

/-- Every binomial coefficient is bounded by the total binomial sum: `binom L K ≤ 2^L`. -/
theorem binom_le_two_pow {L K : PTm n} (hKL : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] le (binom L K) (pw two L) := by
  have hbt : Γ ⊢[PRAAx] ap2 (sumF tBody) (succ L) (pairT L one) ≐ pw two L :=
    binomial_at (Γ := Γ) L one
  have hKL_s : Γ ⊢[PRAAx] le (succ K) (succ L) := succ_le_succ_of_le hKL
  have hsplit := (congrAp2 (sumF tBody) (eq_add_of_le hKL_s) (.eqRefl (pairT L one))).eqTrans
    (sum_split tBody (succ K) (monus (succ L) (succ K)) (pairT L one))
  have hs := sum_succ (Γ := Γ) tBody K (pairT L one)
  have hsub : Syn.subst ![K, pairT L one] tBody =
      binom (fstT (pairT L one)) K * pw (sndT (pairT L one)) K :=
    inst2_t K (pairT L one)
  rw [hsub] at hs
  have hone_pw : Γ ⊢[PRAAx] pw one K ≐ one := by
    let P : Fm PTm (n + 1) := pw one (var 0) ≐ one
    have main : Γ ⊢[PRAAx] P.subst (Syn.inst K) := by
      refine qfIndUpTo K trivial ?_ ?_
      · simp only [P, one, Fm.subst_eq, subst_pw_local,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero]
        exact pw_zero one
      · simp only [P, one, Fm.subst_eq, subst_pw_local,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero]
        refine .impI ?_
        let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift K) :: P :: Γ.map Fm.shift
        have ih : Δ ⊢[PRAAx] pw one (var 0) ≐ one := Prf.hyp1
        exact (pw_succ one (var 0)).eqTrans ((congrMul ih (.eqRefl one)).eqTrans (one_mul one))
    simpa only [P, one, Fm.subst_eq, subst_pw_local,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero] using main
  have hterm : Γ ⊢[PRAAx] binom (fstT (pairT L one)) K * pw (sndT (pairT L one)) K ≐ binom L K :=
    (congrMul (congrBinom' (fst_pair L one) (.eqRefl K))
      ((congrPw (snd_pair L one) (.eqRefl K)).eqTrans hone_pw)).eqTrans
      (Common.mul_one_right (binom L K))
  have h1 : Γ ⊢[PRAAx] le (binom L K) (ap2 (sumF tBody) (succ K) (pairT L one)) :=
    le_congr hterm hs.eqSymm (le_add_left _ _)
  have h2 : Γ ⊢[PRAAx] le (ap2 (sumF tBody) (succ K) (pairT L one)) (pw two L) :=
    le_congr (.eqRefl _) (hsplit.eqSymm.eqTrans hbt) (le_add_right _ _)
  exact le_trans h1 h2

/-- Trivial binary-log entropy ceiling: `blog(binom L K) ≤ L` for all `K ≤ L`. -/
theorem blog_binom_le_self {L K : PTm n} (hKL : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] le (blog (binom L K)) L := by
  refine .orE (le_total (blog (binom L K)) L) Prf.hyp0 ?_
  refine .orE (lt_or_eq_of_le (Prf.hyp0 : (le L (blog (binom L K)) :: Γ) ⊢[PRAAx] _)) ?_ ?_
  · let Δ : List (Fm PTm n) := lt L (blog (binom L K)) :: le L (blog (binom L K)) :: Γ
    have hlo : Δ ⊢[PRAAx] le (pw two (succ L)) (binom L K) :=
      le_trans (pw_le_pw_exp Common.one_le_two Prf.hyp0) (pw_blog_le (binom_pos_of_le hKL.wk.wk))
    have hlt : Δ ⊢[PRAAx] lt (pw two L) (pw two (succ L)) :=
      pw_lt_pw_exp (le_refl two) (le_refl (succ L))
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hlt (le_trans hlo (binom_le_two_pow hKL.wk.wk))))
  · let Δe : List (Fm PTm n) := (L ≐ blog (binom L K)) :: le L (blog (binom L K)) :: Γ
    exact le_congr (Prf.hyp0 : Δe ⊢[PRAAx] _) (.eqRefl L) (le_refl L)

/-! ## Section 2: Single-Sensor Activation Inequality & Exponential Degree Decay -/

/-- **Single-Sensor Activation Gain–Cost Inequality (`main.tex` eq. `(r:gaincost)`)**:
if `K ≤ D_f`, `h_z + a + R ≤ Γ_W`, and `K · Γ_W ≤ U + K · h_z + blog(binom D_f K)`,
then `2^R · (a · K) ≤ 2^R · U + 3 · D_f`. -/
theorem sensor_activation_gain_cost {K D_f h_z Γ_W U a R : PTm n}
    (hKD : Γ ⊢[PRAAx] le K D_f)
    (hgain : Γ ⊢[PRAAx] le (h_z + a + R) Γ_W)
    (hact : Γ ⊢[PRAAx] le (K * Γ_W) (U + K * h_z + blog (binom D_f K))) :
    Γ ⊢[PRAAx] le (pw two R * (a * K)) (pw two R * U + num 3 * D_f) := by
  have h1 : Γ ⊢[PRAAx] le (pw two R * (K * (h_z + a + R)))
      (pw two R * (U + K * h_z + blog (binom D_f K))) :=
    mul_le_mul_left (pw two R) (le_trans (mul_le_mul_left K hgain) hact)
  have hleg := dyadic_binomial_legendre (R := R) hKD
  have h2 : Γ ⊢[PRAAx] le (pw two R * (U + K * h_z) + pw two R * blog (binom D_f K))
      (pw two R * (U + K * h_z) + (pw two R * (R * K) + num 3 * D_f)) :=
    add_le_add_left _ hleg
  have hcomb := le_trans (le_congr (.eqRefl _) (by ipra_ring) h1) h2
  have hlhs : Γ ⊢[PRAAx] pw two R * (K * (h_z + a + R)) ≐
      pw two R * (a * K) + pw two R * (K * (h_z + R)) := by ipra_ring
  have hrhs : Γ ⊢[PRAAx] pw two R * (U + K * h_z) + (pw two R * (R * K) + num 3 * D_f) ≐
      (pw two R * U + num 3 * D_f) + pw two R * (K * (h_z + R)) := by ipra_ring
  exact le_of_add_le_add_right (le_congr hlhs hrhs hcomb)

/-- **Single-Sensor Half-Surplus Decay (`main.tex` eq. `(r:consequence)`)**:
under surplus `h_z + 2 r ≤ Γ_W`, `2^r · (r · K) ≤ 2^r · U + 3 · D_f`. -/
theorem sensor_activation_half_surplus {K D_f h_z Γ_W U r : PTm n}
    (hKD : Γ ⊢[PRAAx] le K D_f)
    (hgain : Γ ⊢[PRAAx] le (h_z + two * r) Γ_W)
    (hact : Γ ⊢[PRAAx] le (K * Γ_W) (U + K * h_z + blog (binom D_f K))) :
    Γ ⊢[PRAAx] le (pw two r * (r * K)) (pw two r * U + num 3 * D_f) :=
  sensor_activation_gain_cost hKD
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] h_z + two * r ≐ h_z + r + r) (.eqRefl _) hgain) hact

/-- **Single-Sensor Normalized Pressure Increment Bound (`main.tex` Corollary `\ref{r:surplus}`)**:
if `B ≤ P_W · K`, `K ≤ D_f`, `h_z + 2 r ≤ Γ_W`, and `K · Γ_W ≤ U + K · h_z + blog(binom D_f K)`,
then `2^r · (r · B) ≤ P_W · (2^r · U + 3 · D_f)`. -/
theorem sensor_pressure_increment_single {B P_W K D_f h_z Γ_W U r : PTm n}
    (hB : Γ ⊢[PRAAx] le B (P_W * K))
    (hKD : Γ ⊢[PRAAx] le K D_f)
    (hgain : Γ ⊢[PRAAx] le (h_z + two * r) Γ_W)
    (hact : Γ ⊢[PRAAx] le (K * Γ_W) (U + K * h_z + blog (binom D_f K))) :
    Γ ⊢[PRAAx] le (pw two r * (r * B)) (P_W * (pw two r * U + num 3 * D_f)) := by
  have h1 := mul_le_mul_left (pw two r) (mul_le_mul_left r hB)
  have h2 := mul_le_mul_left P_W (sensor_activation_half_surplus hKD hgain hact)
  exact le_trans (le_congr (.eqRefl _) (by ipra_ring) h1) h2

/-! ## Section 3: Multi-Sensor Summed Activation & Pressure Increment -/

/-- Binary-log binomial entropy summand `blog(binom (d(i, x)) (k(i, x)))`. -/
def sensorEntropyBody (kBody dBody : PTm 2) : PTm 2 :=
  blog (binom dBody kBody)

/-- Weighted activation gain summand `k(i, x) · g(i, x)`. -/
def sensorGainTermBody (kBody gBody : PTm 2) : PTm 2 :=
  kBody * gBody

/-- Combined height-and-entropy summand `k(i, x) · h(i, x) + blog(binom (d(i, x)) (k(i, x)))`. -/
def sensorHeightEntropyBody (kBody hBody dBody : PTm 2) : PTm 2 :=
  kBody * hBody + blog (binom dBody kBody)

private theorem subst_sensorEntropyBody {m : ℕ} (σ : Fin 2 → PTm m) (kBody dBody : PTm 2) :
    Syn.subst σ (sensorEntropyBody kBody dBody) =
      blog (binom (Syn.subst σ dBody) (Syn.subst σ kBody)) := by
  simp only [sensorEntropyBody, subst_blog_local, subst_binom_local]

private theorem subst_sensorGainTermBody {m : ℕ} (σ : Fin 2 → PTm m) (kBody gBody : PTm 2) :
    Syn.subst σ (sensorGainTermBody kBody gBody) =
      Syn.subst σ kBody * Syn.subst σ gBody := by
  simp only [sensorGainTermBody, PTm.subst_mul]

private theorem subst_sensorHeightEntropyBody {m : ℕ} (σ : Fin 2 → PTm m)
    (kBody hBody dBody : PTm 2) :
    Syn.subst σ (sensorHeightEntropyBody kBody hBody dBody) =
      Syn.subst σ kBody * Syn.subst σ hBody +
        blog (binom (Syn.subst σ dBody) (Syn.subst σ kBody)) := by
  simp only [sensorHeightEntropyBody, PTm.subst_add, PTm.subst_mul,
    subst_blog_local, subst_binom_local]

/-- Summed dyadic binomial Legendre transform across `S` sensors:
`2^R · ∑_{i < S} blog(binom d_i k_i) ≤ 2^R · (R · ∑_{i < S} k_i) + 3 · ∑_{i < S} d_i`. -/
theorem dyadic_binomial_legendre_sum (kBody dBody : PTm 2) (S x R : PTm n)
    (hKD : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (inst2 kBody (var 0) (Syn.shift x)) (inst2 dBody (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (pw two R * ap2 (sumF (sensorEntropyBody kBody dBody)) S x)
      (pw two R * (R * ap2 (sumF kBody) S x) + num 3 * ap2 (sumF dBody) S x) := by
  let P : Fm PTm (n + 1) :=
    le (pw two (Syn.shift R) * ap2 (sumF (sensorEntropyBody kBody dBody)) (var 0) (Syn.shift x))
      (pw two (Syn.shift R) * (Syn.shift R * ap2 (sumF kBody) (var 0) (Syn.shift x)) +
        num 3 * ap2 (sumF dBody) (var 0) (Syn.shift x))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst S) := by
    refine qfIndUpTo S trivial ?_ ?_
    · simp only [P, le, num, two, one, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
        PTm.subst_monus, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have hl : Γ ⊢[PRAAx] pw two R * ap2 (sumF (sensorEntropyBody kBody dBody)) zero x ≐ zero :=
        (congrMul (.eqRefl _) (sum_zero _ _)).eqTrans (mul_zero _)
      exact le_congr hl.eqSymm (.eqRefl _) (zero_le _)
    · simp only [P, le, num, two, one, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
        PTm.subst_monus, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift S) :: P :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift S) := Prf.hyp0
      have ih : Δ ⊢[PRAAx]
          le (pw two (Syn.shift R) * ap2 (sumF (sensorEntropyBody kBody dBody)) (var 0) (Syn.shift x))
            (pw two (Syn.shift R) * (Syn.shift R * ap2 (sumF kBody) (var 0) (Syn.shift x)) +
              num 3 * ap2 (sumF dBody) (var 0) (Syn.shift x)) := Prf.hyp1
      have hinst_kd : Δ ⊢[PRAAx]
          lt (var 0) (Syn.shift S) ⟶
            le (inst2 kBody (var 0) (Syn.shift x)) (inst2 dBody (var 0) (Syn.shift x)) :=
        (allE_shift hKD).wk.wk
      have hkd : Δ ⊢[PRAAx]
          le (inst2 kBody (var 0) (Syn.shift x)) (inst2 dBody (var 0) (Syn.shift x)) :=
        hinst_kd.impE hlt
      have hstep := dyadic_binomial_legendre (R := Syn.shift R) hkd
      have hsE : Δ ⊢[PRAAx] ap2 (sumF (sensorEntropyBody kBody dBody)) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF (sensorEntropyBody kBody dBody)) (var 0) (Syn.shift x) +
            blog (binom (inst2 dBody (var 0) (Syn.shift x)) (inst2 kBody (var 0) (Syn.shift x))) := by
        have h := sum_succ (Γ := Δ) (sensorEntropyBody kBody dBody) (var 0) (Syn.shift x)
        rw [subst_sensorEntropyBody] at h; exact h
      have hsK : Δ ⊢[PRAAx] ap2 (sumF kBody) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF kBody) (var 0) (Syn.shift x) + inst2 kBody (var 0) (Syn.shift x) :=
        sum_succ (Γ := Δ) kBody (var 0) (Syn.shift x)
      have hsD : Δ ⊢[PRAAx] ap2 (sumF dBody) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF dBody) (var 0) (Syn.shift x) + inst2 dBody (var 0) (Syn.shift x) :=
        sum_succ (Γ := Δ) dBody (var 0) (Syn.shift x)
      have hadd := Common.add_le_add ih hstep
      exact le_congr
        ((congrMul (.eqRefl _) hsE).eqTrans (by ipra_ring)).eqSymm
        ((congrAdd (congrMul (.eqRefl _) (congrMul (.eqRefl _) hsK))
            (congrMul (.eqRefl _) hsD)).eqTrans (by ipra_ring)).eqSymm
        hadd
  simpa only [P, le, num, two, one, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
    PTm.subst_monus, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

private theorem sum_gain_lower (kBody hBody gBody : PTm 2) (S x a R : PTm n)
    (hgain : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (inst2 hBody (var 0) (Syn.shift x) + Syn.shift a + Syn.shift R)
        (inst2 gBody (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF (sensorGainTermBody kBody hBody)) S x +
        (a + R) * ap2 (sumF kBody) S x)
      (ap2 (sumF (sensorGainTermBody kBody gBody)) S x) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (sumF (sensorGainTermBody kBody hBody)) (var 0) (Syn.shift x) +
        (Syn.shift a + Syn.shift R) * ap2 (sumF kBody) (var 0) (Syn.shift x))
      (ap2 (sumF (sensorGainTermBody kBody gBody)) (var 0) (Syn.shift x))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst S) := by
    refine qfIndUpTo S trivial ?_ ?_
    · simp only [P, le, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have hl : Γ ⊢[PRAAx] ap2 (sumF (sensorGainTermBody kBody hBody)) zero x +
          (a + R) * ap2 (sumF kBody) zero x ≐ zero :=
        (congrAdd (sum_zero _ _) ((congrMul (.eqRefl _) (sum_zero _ _)).eqTrans (mul_zero _))).eqTrans
          (zero_add zero)
      exact le_congr hl.eqSymm (.eqRefl _) (zero_le _)
    · simp only [P, le, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift S) :: P :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift S) := Prf.hyp0
      have ih : Δ ⊢[PRAAx]
          le (ap2 (sumF (sensorGainTermBody kBody hBody)) (var 0) (Syn.shift x) +
              (Syn.shift a + Syn.shift R) * ap2 (sumF kBody) (var 0) (Syn.shift x))
            (ap2 (sumF (sensorGainTermBody kBody gBody)) (var 0) (Syn.shift x)) := Prf.hyp1
      have hgi_imp : Δ ⊢[PRAAx]
          lt (var 0) (Syn.shift S) ⟶
            le (inst2 hBody (var 0) (Syn.shift x) + Syn.shift a + Syn.shift R)
              (inst2 gBody (var 0) (Syn.shift x)) :=
        (allE_shift hgain).wk.wk
      have hgi : Δ ⊢[PRAAx]
          le (inst2 hBody (var 0) (Syn.shift x) + Syn.shift a + Syn.shift R)
            (inst2 gBody (var 0) (Syn.shift x)) :=
        hgi_imp.impE hlt
      have hterm := mul_le_mul_left (inst2 kBody (var 0) (Syn.shift x)) hgi
      have hsH : Δ ⊢[PRAAx] ap2 (sumF (sensorGainTermBody kBody hBody)) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF (sensorGainTermBody kBody hBody)) (var 0) (Syn.shift x) +
            inst2 kBody (var 0) (Syn.shift x) * inst2 hBody (var 0) (Syn.shift x) := by
        have h := sum_succ (Γ := Δ) (sensorGainTermBody kBody hBody) (var 0) (Syn.shift x)
        rw [subst_sensorGainTermBody] at h; exact h
      have hsG : Δ ⊢[PRAAx] ap2 (sumF (sensorGainTermBody kBody gBody)) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF (sensorGainTermBody kBody gBody)) (var 0) (Syn.shift x) +
            inst2 kBody (var 0) (Syn.shift x) * inst2 gBody (var 0) (Syn.shift x) := by
        have h := sum_succ (Γ := Δ) (sensorGainTermBody kBody gBody) (var 0) (Syn.shift x)
        rw [subst_sensorGainTermBody] at h; exact h
      have hsK : Δ ⊢[PRAAx] ap2 (sumF kBody) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF kBody) (var 0) (Syn.shift x) + inst2 kBody (var 0) (Syn.shift x) :=
        sum_succ (Γ := Δ) kBody (var 0) (Syn.shift x)
      have hadd := Common.add_le_add ih hterm
      exact le_congr
        ((congrAdd hsH (congrMul (.eqRefl _) hsK)).eqTrans (by ipra_ring)).eqSymm
        hsG.eqSymm
        hadd
  simpa only [P, le, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

private theorem sum_height_entropy_split (kBody hBody dBody : PTm 2) (S x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (sensorHeightEntropyBody kBody hBody dBody)) S x ≐
      ap2 (sumF (sensorGainTermBody kBody hBody)) S x +
        ap2 (sumF (sensorEntropyBody kBody dBody)) S x := by
  let P : Fm PTm (n + 1) :=
    ap2 (sumF (sensorHeightEntropyBody kBody hBody dBody)) (var 0) (Syn.shift x) ≐
      ap2 (sumF (sensorGainTermBody kBody hBody)) (var 0) (Syn.shift x) +
        ap2 (sumF (sensorEntropyBody kBody dBody)) (var 0) (Syn.shift x)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst S) := by
    refine qfIndUpTo S trivial ?_ ?_
    · simp only [P, Fm.subst_eq, PTm.subst_add, subst_ap2,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact (sum_zero _ _).eqTrans ((congrAdd (sum_zero _ _) (sum_zero _ _)).eqTrans (zero_add zero)).eqSymm
    · simp only [P, Fm.subst_eq, PTm.subst_add, subst_ap2,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift S) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx]
          ap2 (sumF (sensorHeightEntropyBody kBody hBody dBody)) (var 0) (Syn.shift x) ≐
            ap2 (sumF (sensorGainTermBody kBody hBody)) (var 0) (Syn.shift x) +
              ap2 (sumF (sensorEntropyBody kBody dBody)) (var 0) (Syn.shift x) := Prf.hyp1
      have hsHE : Δ ⊢[PRAAx]
          ap2 (sumF (sensorHeightEntropyBody kBody hBody dBody)) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF (sensorHeightEntropyBody kBody hBody dBody)) (var 0) (Syn.shift x) +
            (inst2 kBody (var 0) (Syn.shift x) * inst2 hBody (var 0) (Syn.shift x) +
              blog (binom (inst2 dBody (var 0) (Syn.shift x)) (inst2 kBody (var 0) (Syn.shift x)))) := by
        have h := sum_succ (Γ := Δ) (sensorHeightEntropyBody kBody hBody dBody) (var 0) (Syn.shift x)
        rw [subst_sensorHeightEntropyBody] at h; exact h
      have hsH : Δ ⊢[PRAAx] ap2 (sumF (sensorGainTermBody kBody hBody)) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF (sensorGainTermBody kBody hBody)) (var 0) (Syn.shift x) +
            inst2 kBody (var 0) (Syn.shift x) * inst2 hBody (var 0) (Syn.shift x) := by
        have h := sum_succ (Γ := Δ) (sensorGainTermBody kBody hBody) (var 0) (Syn.shift x)
        rw [subst_sensorGainTermBody] at h; exact h
      have hsE : Δ ⊢[PRAAx] ap2 (sumF (sensorEntropyBody kBody dBody)) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF (sensorEntropyBody kBody dBody)) (var 0) (Syn.shift x) +
            blog (binom (inst2 dBody (var 0) (Syn.shift x)) (inst2 kBody (var 0) (Syn.shift x))) := by
        have h := sum_succ (Γ := Δ) (sensorEntropyBody kBody dBody) (var 0) (Syn.shift x)
        rw [subst_sensorEntropyBody] at h; exact h
      exact hsHE.eqTrans ((congrAdd ih (.eqRefl _)).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] _ ≐
          (ap2 (sumF (sensorGainTermBody kBody hBody)) (var 0) (Syn.shift x) +
            inst2 kBody (var 0) (Syn.shift x) * inst2 hBody (var 0) (Syn.shift x)) +
          (ap2 (sumF (sensorEntropyBody kBody dBody)) (var 0) (Syn.shift x) +
            blog (binom (inst2 dBody (var 0) (Syn.shift x)) (inst2 kBody (var 0) (Syn.shift x))))).eqTrans
          (congrAdd hsH.eqSymm hsE.eqSymm)))
  simpa only [P, Fm.subst_eq, PTm.subst_add, subst_ap2,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-- **Multi-Sensor Activation Gain–Cost Inequality (`main.tex` Theorem `\ref{r:activation}`
+ eq. `(r:gaincost)`)**: across `S` new sensors with `k_i ≤ d_i`, `h_i + a + R ≤ Γ_i`, and
`∑_{i < S} k_i Γ_i ≤ U + ∑_{i < S} (k_i h_i + blog(binom d_i k_i))`, we have
`2^R · (a · ∑ k_i) ≤ 2^R · U + 3 · ∑ d_i`. -/
theorem multi_sensor_activation_gain_cost (kBody hBody dBody gBody : PTm 2)
    (S x U a R : PTm n)
    (hKD : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (inst2 kBody (var 0) (Syn.shift x)) (inst2 dBody (var 0) (Syn.shift x))))
    (hgain : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (inst2 hBody (var 0) (Syn.shift x) + Syn.shift a + Syn.shift R)
        (inst2 gBody (var 0) (Syn.shift x))))
    (hact : Γ ⊢[PRAAx] le (ap2 (sumF (sensorGainTermBody kBody gBody)) S x)
      (U + ap2 (sumF (sensorHeightEntropyBody kBody hBody dBody)) S x)) :
    Γ ⊢[PRAAx] le (pw two R * (a * ap2 (sumF kBody) S x))
      (pw two R * U + num 3 * ap2 (sumF dBody) S x) := by
  have hg := sum_gain_lower kBody hBody gBody S x a R hgain
  have hsp := sum_height_entropy_split (Γ := Γ) kBody hBody dBody S x
  have hchain : Γ ⊢[PRAAx] le (pw two R * (ap2 (sumF (sensorGainTermBody kBody hBody)) S x +
        (a + R) * ap2 (sumF kBody) S x))
      (pw two R * (U + (ap2 (sumF (sensorGainTermBody kBody hBody)) S x +
        ap2 (sumF (sensorEntropyBody kBody dBody)) S x))) :=
    mul_le_mul_left (pw two R) (le_trans hg (le_congr (.eqRefl _) (congrAdd (.eqRefl U) hsp) hact))
  have hleg := dyadic_binomial_legendre_sum kBody dBody S x R hKD
  have hcomb := le_trans (le_congr (.eqRefl _) (by ipra_ring) hchain)
    (add_le_add_left (pw two R * (U + ap2 (sumF (sensorGainTermBody kBody hBody)) S x)) hleg)
  have hlhs : Γ ⊢[PRAAx]
      pw two R * (ap2 (sumF (sensorGainTermBody kBody hBody)) S x + (a + R) * ap2 (sumF kBody) S x) ≐
      pw two R * (a * ap2 (sumF kBody) S x) +
        (pw two R * ap2 (sumF (sensorGainTermBody kBody hBody)) S x +
          pw two R * (R * ap2 (sumF kBody) S x)) := by ipra_ring
  have hrhs : Γ ⊢[PRAAx]
      pw two R * (U + ap2 (sumF (sensorGainTermBody kBody hBody)) S x) +
        (pw two R * (R * ap2 (sumF kBody) S x) + num 3 * ap2 (sumF dBody) S x) ≐
      (pw two R * U + num 3 * ap2 (sumF dBody) S x) +
        (pw two R * ap2 (sumF (sensorGainTermBody kBody hBody)) S x +
          pw two R * (R * ap2 (sumF kBody) S x)) := by ipra_ring
  exact le_of_add_le_add_right (le_congr hlhs hrhs hcomb)

/-- **Multi-Sensor Half-Surplus Decay (`main.tex` eq. `(r:consequence)`)**:
with `h_i + 2 r ≤ Γ_i`, `2^r · (r · ∑ k_i) ≤ 2^r · U + 3 · ∑ d_i`. -/
theorem multi_sensor_half_surplus (kBody hBody dBody gBody : PTm 2)
    (S x U r : PTm n)
    (hKD : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (inst2 kBody (var 0) (Syn.shift x)) (inst2 dBody (var 0) (Syn.shift x))))
    (hgain : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (inst2 hBody (var 0) (Syn.shift x) + Syn.shift r + Syn.shift r)
        (inst2 gBody (var 0) (Syn.shift x))))
    (hact : Γ ⊢[PRAAx] le (ap2 (sumF (sensorGainTermBody kBody gBody)) S x)
      (U + ap2 (sumF (sensorHeightEntropyBody kBody hBody dBody)) S x)) :
    Γ ⊢[PRAAx] le (pw two r * (r * ap2 (sumF kBody) S x))
      (pw two r * U + num 3 * ap2 (sumF dBody) S x) :=
  multi_sensor_activation_gain_cost kBody hBody dBody gBody S x U r r hKD hgain hact

/-- **Multi-Sensor Normalized Pressure Increment Bound (`main.tex` Corollary `\ref{r:surplus}`)**:
if `B ≤ P_W · ∑ k_i`, then `2^r · (r · B) ≤ P_W · (2^r · U + 3 · ∑ d_i)`. -/
theorem multi_sensor_pressure_increment (kBody hBody dBody gBody : PTm 2)
    (B P_W S x U r : PTm n)
    (hB : Γ ⊢[PRAAx] le B (P_W * ap2 (sumF kBody) S x))
    (hKD : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (inst2 kBody (var 0) (Syn.shift x)) (inst2 dBody (var 0) (Syn.shift x))))
    (hgain : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (inst2 hBody (var 0) (Syn.shift x) + Syn.shift r + Syn.shift r)
        (inst2 gBody (var 0) (Syn.shift x))))
    (hact : Γ ⊢[PRAAx] le (ap2 (sumF (sensorGainTermBody kBody gBody)) S x)
      (U + ap2 (sumF (sensorHeightEntropyBody kBody hBody dBody)) S x)) :
    Γ ⊢[PRAAx] le (pw two r * (r * B))
      (P_W * (pw two r * U + num 3 * ap2 (sumF dBody) S x)) := by
  have h1 := mul_le_mul_left (pw two r) (mul_le_mul_left r hB)
  have h2 := mul_le_mul_left P_W (multi_sensor_half_surplus kBody hBody dBody gBody S x U r hKD hgain hact)
  exact le_trans (le_congr (.eqRefl _) (by ipra_ring) h1) h2

end LeanProofs.IPRA.Combinatorics.BinomialLegendreActivation
