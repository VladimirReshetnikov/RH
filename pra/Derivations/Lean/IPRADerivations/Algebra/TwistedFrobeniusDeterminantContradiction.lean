import IPRADerivations.Algebra.VandermondeFrobeniusDivisibility
import IPRADerivations.AnalyticNumberTheory.Riemann.BinaryLogarithmBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.DiophantineNumberTheory.Coprime

/-!
# Twisted-Frobenius Multi-Block & Multi-Prime Divisibility vs Archimedean Bound Contradiction

General embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` imports) of
the tensor-block `p`-adic accumulation and multi-prime divisibility versus archimedean upper-bound
determinant contradiction (cf. `pra/Derivations/RH-PRIME-BANDS.md` and Dec 11, 2026 ERH preprint
§§4–5):

1. **Section 1 — Tensor-Block Prime-Power Divisibility Accumulation**:
   - `pow_dvd_mul_of_pow_dvd`: `p^a ∣ X` and `p^b ∣ Y` imply `p^{a + b} ∣ X · Y`.
   - `pow_dvd_prod_var`: `∀ i < K, p^{e(i)} ∣ f(i)` implies `p^{∑_{i < K} e(i)} ∣ ∏_{i < K} f(i)`.
   - `pow_dvd_prod_uniform`: `∀ i < K, p^a ∣ f(i)` implies `p^{K · a} ∣ ∏_{i < K} f(i)`.
   - `tensor_frobenius_product_dvd`: combines `VandermondeFrobeniusDivisibility.frobenius_product_dvd_block`
     with `pow_dvd_prod_uniform` across `K` Frobenius blocks.

2. **Section 2 — Multi-Prime Divisibility Product & Binary-Logarithm Power Lower Bound**:
   - `primePowBody`, `primeBlogWeightBody`.
   - `coprime_prime_pow_prefix`: any prime `q ≥ M` is coprime to `∏_{p < M prime} p^{E(p)}` and
     all its powers `q^e`.
   - `dvd_mul_of_coprime`: `gcd(A, B) = 1`, `A ∣ D`, `B ∣ D` imply `A · B ∣ D`.
   - `multi_prime_pow_prod_dvd`: `∀ p < P prime, p^{E(p)} ∣ D` implies
     `(∏_{p < P prime} p^{E(p)}) ∣ D`.
   - `two_pow_blog_sum_le_prime_pow_prod`:
     `2^{∑_{p < P prime} blog(p) · E(p)} ≤ ∏_{p < P prime} p^{E(p)}`.

3. **Section 3 — Archimedean Upper Bound vs Multi-Prime Divisibility Contradiction**:
   - `zero_of_dvd_lt_pos`: `1 ≤ M`, `M ∣ D`, and `D < M` imply `D = 0`.
   - `det_zero_of_blog_divisibility_gt_arch`: if `∀ p < P prime, p^{E(p)} ∣ D`,
     `D < 2^{B_arch}`, and `B_arch ≤ ∑_{p < P prime} blog(p) · E(p)`, then `D = 0`.
   - `contradiction_of_nonzero_det_and_prime_excess`: with `1 ≤ D`, derives `⊥`.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Algebra.TwistedFrobeniusDeterminantContradiction

open_ipra exports
open LeanProofs.IPRA.Algebra.VandermondeFrobeniusDivisibility
  (quoColBody frobColBody frobenius_product_dvd_block)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog pw_blog_le)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (prime_dvd_pw subst_isP)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' eq_of_dvd' dvd_le' coprime_pow_right coprime_mul_left gauss)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pw_pos_of_one_le {p : PTm n} (hp : Γ ⊢[PRAAx] le one p) (a : PTm n) :
    Γ ⊢[PRAAx] pw p a ≐ succ (pred (pw p a)) :=
  Common.pos_of_one_le (pw_one_le hp a)

/-! ## Section 1: Tensor-Block Prime-Power Divisibility Accumulation -/

/-- If `1 ≤ p`, `p^a ∣ X`, and `p^b ∣ Y`, then `p^{a + b} ∣ X · Y`. -/
theorem pow_dvd_mul_of_pow_dvd {p a b X Y : PTm n}
    (hp1 : Γ ⊢[PRAAx] le one p)
    (hX : Γ ⊢[PRAAx] dvd (pw p a) X) (hY : Γ ⊢[PRAAx] dvd (pw p b) Y) :
    Γ ⊢[PRAAx] dvd (pw p (a + b)) (X * Y) := by
  have hpa := pw_pos_of_one_le hp1 a
  have hpb := pw_pos_of_one_le hp1 b
  have hpab := pw_pos_of_one_le hp1 (a + b)
  have eX := eq_of_dvd' hpa hX
  have eY := eq_of_dvd' hpb hY
  have eXY : Γ ⊢[PRAAx] X * Y ≐ pw p (a + b) * (quo X (pw p a) * quo Y (pw p b)) := by
    refine (congrMul eX eY).eqTrans ?_
    refine .eqTrans ?_ (congrMul (pw_add p a b).eqSymm (.eqRefl _))
    ipra_ring
  exact dvd_of_eq' hpab eXY

/-- Variable-exponent product accumulation: `∀ i < K, p^{e(i)} ∣ f(i)` implies
`p^{∑_{i < K} e(i)} ∣ ∏_{i < K} f(i)`. -/
theorem pow_dvd_prod_var (e f : PTm 2) (p K xe xf : PTm n)
    (hp1 : Γ ⊢[PRAAx] le one p)
    (hall : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      dvd (pw (Syn.shift p) (inst2 e (var 0) (Syn.shift xe))) (inst2 f (var 0) (Syn.shift xf)))) :
    Γ ⊢[PRAAx] dvd (pw p (ap2 (sumF e) K xe)) (ap2 (prodF f) K xf) := by
  let P : Fm PTm (n + 1) :=
    dvd (pw (Syn.shift p) (ap2 (sumF e) (var 0) (Syn.shift xe)))
      (ap2 (prodF f) (var 0) (Syn.shift xf))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst K) := by
    refine qfIndUpTo K (by simp [P, dvd]) ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift, dvd, rem, pw]
      exact (congrAp2 remF (prod_zero f xf) ((congrAp2 powF (sum_zero e xe) (.eqRefl p)).eqTrans (pw_zero p))).eqTrans
        (AnalyticNumberTheory.Euler.rem_one _)
    · simp only [P, Fm.subst_eq, subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift, dvd, rem, pw]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift K) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] dvd (pw (Syn.shift p) (ap2 (sumF e) (var 0) (Syn.shift xe)))
          (ap2 (prodF f) (var 0) (Syn.shift xf)) := Prf.hyp1
      have hstep : Δ ⊢[PRAAx] dvd (pw (Syn.shift p) (inst2 e (var 0) (Syn.shift xe)))
          (inst2 f (var 0) (Syn.shift xf)) :=
        (hall.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
      have hmul := pow_dvd_mul_of_pow_dvd (Order.shift_one_le hp1).wk.wk ih hstep
      exact (congrAp2 remF (prod_succ' f (var 0) (Syn.shift xf))
        (congrAp2 powF (sum_succ' e (var 0) (Syn.shift xe)) (.eqRefl (Syn.shift p)))).eqTrans hmul
  simpa only [P, Fm.subst_eq, subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift, dvd, rem, pw] using main

/-- Uniform-exponent product accumulation: `∀ i < K, p^a ∣ f(i)` implies `p^{K · a} ∣ ∏_{i < K} f(i)`. -/
theorem pow_dvd_prod_uniform (f : PTm 2) (p K a xf : PTm n)
    (hp1 : Γ ⊢[PRAAx] le one p)
    (hall : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      dvd (pw (Syn.shift p) (Syn.shift a)) (inst2 f (var 0) (Syn.shift xf)))) :
    Γ ⊢[PRAAx] dvd (pw p (K * a)) (ap2 (prodF f) K xf) := by
  let P : Fm PTm (n + 1) :=
    dvd (pw (Syn.shift p) (var 0 * Syn.shift a)) (ap2 (prodF f) (var 0) (Syn.shift xf))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst K) := by
    refine qfIndUpTo K (by simp [P, dvd]) ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_mul, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift, dvd, rem, pw]
      exact (congrAp2 remF (prod_zero f xf) ((congrAp2 powF (zero_mul a) (.eqRefl p)).eqTrans (pw_zero p))).eqTrans
        (AnalyticNumberTheory.Euler.rem_one _)
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_mul, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, dvd, rem, pw]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift K) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] dvd (pw (Syn.shift p) (var 0 * Syn.shift a))
          (ap2 (prodF f) (var 0) (Syn.shift xf)) := Prf.hyp1
      have hstep : Δ ⊢[PRAAx] dvd (pw (Syn.shift p) (Syn.shift a))
          (inst2 f (var 0) (Syn.shift xf)) :=
        (hall.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
      have hmul := pow_dvd_mul_of_pow_dvd (Order.shift_one_le hp1).wk.wk ih hstep
      exact (congrAp2 remF (prod_succ' f (var 0) (Syn.shift xf))
        (congrAp2 powF (succ_mul (var 0) (Syn.shift a)) (.eqRefl (Syn.shift p)))).eqTrans hmul
  simpa only [P, Fm.subst_eq, subst_ap2, PTm.subst_mul, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift, dvd, rem, pw] using main

/-- **Tensor-Block Frobenius Divisibility**: across `K` Frobenius blocks of size `q · p`, the
product of the block determinants/minors is divisible by `p^{K · p · quo (q * pred q) 2}`. -/
theorem tensor_frobenius_product_dvd (B : PTm 2) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (K q xB : PTm n)
    (hB : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      dvd (pw (Syn.shift p) (Syn.shift p * quo (Syn.shift q * pred (Syn.shift q)) two))
        (inst2 B (var 0) (Syn.shift xB)))) :
    Γ ⊢[PRAAx] dvd (pw p (K * (p * quo (q * pred q) two))) (ap2 (prodF B) K xB) := by
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp.andE₁
  refine pow_dvd_prod_uniform B p K (p * quo (q * pred q) two) xB hp1 ?_
  have hsh : Syn.shift (p * quo (q * pred q) two) =
      Syn.shift p * quo (Syn.shift q * pred (Syn.shift q)) two := by
    simp [Syn.shift, two]
  rw [hsh]; exact hB

/-- Direct specialization where each block factor is `∏_{j < q · p} frobTerm p j y(j, x)`. -/
theorem frobenius_multi_block_dvd (y : PTm 2) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (K q x : PTm n) :
    let blockBody : PTm 2 := ap2 (prodF (frobColBody y)) (fstT (var 1) * fstT (sndT (var 1)))
      (pairT (fstT (sndT (var 1))) (sndT (sndT (var 1))))
    Γ ⊢[PRAAx] dvd (pw p (K * (p * quo (q * pred q) two)))
      (ap2 (prodF blockBody) K (pairT q (pairT p x))) := by
  intro blockBody
  refine tensor_frobenius_product_dvd blockBody hp K q (pairT q (pairT p x)) (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
  have hps : Δ ⊢[PRAAx] prime (Syn.shift p) := (AnalyticNumberTheory.Fermat.prime_shift hp).wk
  have hblk := frobenius_product_dvd_block (Γ := Δ) y hps (Syn.shift q) (Syn.shift x)
  have heq : Δ ⊢[PRAAx] inst2 blockBody (var 0) (Syn.shift (pairT q (pairT p x))) ≐
      ap2 (prodF (frobColBody y)) (Syn.shift q * Syn.shift p) (pairT (Syn.shift p) (Syn.shift x)) := by
    simp only [blockBody, inst2, shift_pairT, subst_ap2, subst_pairT, PTm.subst_mul,
      subst_fstT, subst_sndT]
    have hq := fst_pair (Γ := Δ) (Syn.shift q) (pairT (Syn.shift p) (Syn.shift x))
    have hp_eq := (snd_pair (Γ := Δ) (Syn.shift q) (pairT (Syn.shift p) (Syn.shift x))).fstE
    have hx_eq := (snd_pair (Γ := Δ) (Syn.shift q) (pairT (Syn.shift p) (Syn.shift x))).sndE
    exact congrAp2 (prodF (frobColBody y)) (congrMul hq hp_eq) (congrPairT hp_eq hx_eq)
  exact (congrAp2 remF heq (.eqRefl _)).eqTrans hblk

/-! ## Section 2: Multi-Prime Divisibility Product & Binary-Logarithm Power Lower Bound -/

/-- Prime-power factor `p^{isP(p) · E(p, x)}` over `0 = p`, `1 = x`. -/
def primePowBody (E : PTm 2) : PTm 2 := pw (var 0) (isP (var 0) * E)

theorem inst2_primePowBody (E : PTm 2) (p x : PTm n) :
    inst2 (primePowBody E) p x = pw p (isP p * inst2 E p x) := by
  simp [primePowBody, inst2, pw]

/-- Binary-log weighted exponent `isP(p) · blog(p) · E(p, x)` over `0 = p`, `1 = x`. -/
def primeBlogWeightBody (E : PTm 2) : PTm 2 := isP (var 0) * blog (var 0) * E

theorem inst2_primeBlogWeightBody (E : PTm 2) (p x : PTm n) :
    inst2 (primeBlogWeightBody E) p x = isP p * blog p * inst2 E p x := by
  simp [primeBlogWeightBody, inst2, blog]

theorem primePowBody_pos (E : PTm 2) (p x : PTm n) :
    Γ ⊢[PRAAx] pw p (isP p * inst2 E p x) ≐ succ (pred (pw p (isP p * inst2 E p x))) :=
  AnalyticNumberTheory.FactorVector.f_pos p (inst2 E p x)

theorem primePowProd_pos (E : PTm 2) (P x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (primePowBody E)) P x ≐ succ (pred (ap2 (prodF (primePowBody E)) P x)) := by
  refine prod_pos_bounded _ _ _ (.allImpI ?_)
  rw [inst2_primePowBody]
  exact primePowBody_pos E _ _

/-- Two coprime positive divisors of `D` have product dividing `D`. -/
theorem dvd_mul_of_coprime {A B D : PTm n}
    (hAp : Γ ⊢[PRAAx] A ≐ succ (pred A)) (hBp : Γ ⊢[PRAAx] B ≐ succ (pred B))
    (hcop : Γ ⊢[PRAAx] gcd A B ≐ one)
    (hA : Γ ⊢[PRAAx] dvd A D) (hB : Γ ⊢[PRAAx] dvd B D) :
    Γ ⊢[PRAAx] dvd (A * B) D := by
  have hABp : Γ ⊢[PRAAx] A * B ≐ succ (pred (A * B)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _ (Common.one_le_of_pos hAp) (Common.one_le_of_pos hBp))
  have eA := eq_of_dvd' hAp hA
  have hB_q : Γ ⊢[PRAAx] dvd B (quo D A) :=
    gauss hBp (Gcd.coprime_symm hcop) ((congrAp2 remF eA.eqSymm (.eqRefl B)).eqTrans hB)
  have eQ := eq_of_dvd' hBp hB_q
  have eD : Γ ⊢[PRAAx] D ≐ (A * B) * quo (quo D A) B := by
    refine eA.eqTrans ((congrMul (.eqRefl A) eQ).eqTrans ?_)
    ipra_ring
  exact dvd_of_eq' hABp eD

/-- Any prime `q ≥ M` does not divide `∏_{p < M prime} p^{E(p)}`, so it is coprime to every `q^e`. -/
theorem coprime_prime_pow_prefix (E : PTm 2) (M x : PTm n) {q e : PTm n}
    (hq : Γ ⊢[PRAAx] prime q) (hMq : Γ ⊢[PRAAx] le M q) :
    Γ ⊢[PRAAx] gcd (ap2 (prodF (primePowBody E)) M x) (pw q e) ≐ one := by
  have hnd : Γ ⊢[PRAAx] neg (dvd q (ap2 (prodF (primePowBody E)) M x)) := by
    let P : Fm PTm (n + 1) :=
      le (var 0) (Syn.shift q) ⟶ neg (dvd (Syn.shift q) (ap2 (prodF (primePowBody E)) (var 0) (Syn.shift x)))
    have main : Γ ⊢[PRAAx] P.subst (Syn.inst M) := by
      refine qfIndUpTo M ⟨le_QF _ _, by simp [dvd]⟩ ?_ ?_
      · simp only [P, neg, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_le, subst_ap2,
          ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, dvd, rem]
        refine .impI (.impI ?_)
        have hqs : (dvd q (ap2 (prodF (primePowBody E)) zero x) :: le zero q :: Γ) ⊢[PRAAx] prime q := hq.wk.wk
        exact .impE (AnalyticNumberTheory.ValuationMul.not_dvd_one hqs.andE₁)
          ((congrAp2 remF (prod_zero (primePowBody E) x).eqSymm (.eqRefl q)).eqTrans Prf.hyp0)
      · simp only [P, neg, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_le, subst_ap2,
          ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift, dvd, rem]
        refine .impI (.impI (.impI ?_))
        let Δ : List (Fm PTm (n + 1)) :=
          dvd (Syn.shift q) (ap2 (prodF (primePowBody E)) (succ (var 0)) (Syn.shift x)) ::
          le (succ (var 0)) (Syn.shift q) :: lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift
        have hqs : Δ ⊢[PRAAx] prime (Syn.shift q) :=
          (AnalyticNumberTheory.Fermat.prime_shift hq).wk.wk.wk.wk
        have hd := euclid_lemma_at hqs
          ((congrAp2 remF (prod_succ' (primePowBody E) (var 0) (Syn.shift x)).eqSymm (.eqRefl _)).eqTrans Prf.hyp0)
        refine .orE hd ?_ ?_
        · have ih := (Prf.hyp3.wk : (dvd (Syn.shift q) (ap2 (prodF (primePowBody E)) (var 0) (Syn.shift x)) :: Δ) ⊢[PRAAx] P).impE
            (le_trans (le_succ_self (var 0 : PTm (n + 1))) (Prf.hyp2 : (dvd (Syn.shift q) (ap2 (prodF (primePowBody E)) (var 0) (Syn.shift x)) :: Δ) ⊢[PRAAx] le (succ (var 0)) (Syn.shift q)))
          exact .impE ih Prf.hyp0
        · let Δ2 : List (Fm PTm (n + 1)) :=
            dvd (Syn.shift q) (inst2 (primePowBody E) (var 0) (Syn.shift x)) :: Δ
          have hfac : Δ2 ⊢[PRAAx]
              dvd (Syn.shift q) (pw (var 0) (isP (var 0) * inst2 E (var 0) (Syn.shift x))) := by
            rw [← inst2_primePowBody]; exact Prf.hyp0
          refine .orE (isP_01 (Γ := Δ2) (var 0)) ?_ ?_
          · let Δ20 : List (Fm PTm (n + 1)) := (isP (var 0) ≐ zero) :: Δ2
            have h1 := AnalyticNumberTheory.FactorVector.f_zero (Γ := Δ20)
              (e := inst2 E (var 0) (Syn.shift x)) Prf.hyp0
            exact .impE (AnalyticNumberTheory.ValuationMul.not_dvd_one hqs.wk.wk.andE₁)
              ((congrAp2 remF h1.eqSymm (.eqRefl _)).eqTrans hfac.wk)
          · let Δ21 : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Δ2
            have h1 := AnalyticNumberTheory.FactorVector.f_one (Γ := Δ21)
              (e := inst2 E (var 0) (Syn.shift x)) Prf.hyp0
            have hdpw := (congrAp2 remF h1.eqSymm (.eqRefl _)).eqTrans hfac.wk
            have hdv := prime_dvd_pw hqs.wk.wk hdpw
            have hpos : Δ21 ⊢[PRAAx] var 0 ≐ succ (pred (var 0)) :=
              AnalyticNumberTheory.ValuationMul.p_pos (prime_of_isP (Γ := Δ21) Prf.hyp0).andE₁
            have hle := dvd_le' (AnalyticNumberTheory.ValuationMul.p_pos hqs.wk.wk.andE₁) hdv hpos
            exact lt_irrefl (var 0) _ (le_trans (Prf.hyp3 : Δ21 ⊢[PRAAx] le (succ (var 0)) (Syn.shift q)) hle)
    simp only [P, neg, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_le, subst_ap2,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, dvd, rem] at main
    exact main.impE hMq
  exact coprime_pow_right (Gcd.coprime_symm (gcd_prime hq hnd)) e

/-- **Multi-Prime Divisibility Product**: if `p^{E(p)} ∣ D` for every prime `p < P`, then
`(∏_{p < P prime} p^{E(p)}) ∣ D`. -/
theorem multi_prime_pow_prod_dvd (E : PTm 2) (P x D : PTm n)
    (hall : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶
      (isP (var 0) ≐ one) ⟶ dvd (pw (var 0) (inst2 E (var 0) (Syn.shift x))) (Syn.shift D))) :
    Γ ⊢[PRAAx] dvd (ap2 (prodF (primePowBody E)) P x) D := by
  let Q_inv : Fm PTm (n + 1) :=
    dvd (ap2 (prodF (primePowBody E)) (var 0) (Syn.shift x)) (Syn.shift D)
  have main : Γ ⊢[PRAAx] Q_inv.subst (Syn.inst P) := by
    refine qfIndUpTo P (by simp [Q_inv, dvd]) ?_ ?_
    · simp only [Q_inv, Fm.subst_eq, subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift, dvd, rem]
      exact (congrAp2 remF (.eqRefl D) (prod_zero (primePowBody E) x)).eqTrans
        (AnalyticNumberTheory.Euler.rem_one D)
    · simp only [Q_inv, Fm.subst_eq, subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift, dvd, rem]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift P) :: Q_inv :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] dvd (ap2 (prodF (primePowBody E)) (var 0) (Syn.shift x)) (Syn.shift D) := Prf.hyp1
      have hsucc := prod_succ' (Γ := Δ) (primePowBody E) (var 0) (Syn.shift x)
      rw [inst2_primePowBody] at hsucc
      refine .orE (isP_01 (var 0)) ?_ ?_
      · have heq := hsucc.wk.eqTrans
          ((congrMul (.eqRefl _) (AnalyticNumberTheory.FactorVector.f_zero Prf.hyp0)).eqTrans
            (Common.mul_one_right _))
        exact (congrAp2 remF (.eqRefl _) heq).eqTrans ih.wk
      · have hpr : ((isP (var 0) ≐ one) :: Δ) ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
        have heq := hsucc.wk.eqTrans (congrMul (.eqRefl _) (AnalyticNumberTheory.FactorVector.f_one Prf.hyp0))
        have hBd : ((isP (var 0) ≐ one) :: Δ) ⊢[PRAAx]
            dvd (pw (var 0) (inst2 E (var 0) (Syn.shift x))) (Syn.shift D) :=
          ((hall.allOpen.wk.wk.wk : _ ⊢[PRAAx] _).impE Prf.hyp1).impE Prf.hyp0
        have hcop := coprime_prime_pow_prefix E (var 0) (Syn.shift x)
          (e := inst2 E (var 0) (Syn.shift x)) hpr (le_refl (var 0))
        have hAp := primePowProd_pos (Γ := (isP (var 0) ≐ one) :: Δ) E (var 0) (Syn.shift x)
        have hBp := pw_pos_of_one_le (le_trans Common.one_le_two hpr.andE₁) (inst2 E (var 0) (Syn.shift x))
        exact (congrAp2 remF (.eqRefl _) heq).eqTrans (dvd_mul_of_coprime hAp hBp hcop ih.wk hBd)
  simpa only [Q_inv, Fm.subst_eq, subst_ap2, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift, dvd, rem] using main

/-- **Binary-Logarithm Weighted Power Lower Bound**:
`2^{∑_{p < P prime} blog(p) · E(p)} ≤ ∏_{p < P prime} p^{E(p)}`. -/
theorem two_pow_blog_sum_le_prime_pow_prod (E : PTm 2) (P x : PTm n) :
    Γ ⊢[PRAAx] le (pw two (ap2 (sumF (primeBlogWeightBody E)) P x))
      (ap2 (prodF (primePowBody E)) P x) := by
  let Q_inv : Fm PTm (n + 1) :=
    le (pw two (ap2 (sumF (primeBlogWeightBody E)) (var 0) (Syn.shift x)))
      (ap2 (prodF (primePowBody E)) (var 0) (Syn.shift x))
  have main : Γ ⊢[PRAAx] Q_inv.subst (Syn.inst P) := by
    refine qfIndUpTo P (le_QF _ _) ?_ ?_
    · simp only [Q_inv, subst_le, subst_ap2, two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, pw]
      exact le_congr ((congrAp2 powF (sum_zero _ _) (.eqRefl two)).eqTrans (pw_zero two)).eqSymm
        (prod_zero _ _).eqSymm (le_refl one)
    · simp only [Q_inv, subst_le, subst_ap2, two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, pw]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift P) :: Q_inv :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] le (pw two (ap2 (sumF (primeBlogWeightBody E)) (var 0) (Syn.shift x)))
          (ap2 (prodF (primePowBody E)) (var 0) (Syn.shift x)) := Prf.hyp1
      have eL := sum_succ' (Γ := Δ) (primeBlogWeightBody E) (var 0) (Syn.shift x)
      have eR := prod_succ' (Γ := Δ) (primePowBody E) (var 0) (Syn.shift x)
      rw [inst2_primeBlogWeightBody] at eL
      rw [inst2_primePowBody] at eR
      have hfac : Δ ⊢[PRAAx]
          le (pw two (isP (var 0) * blog (var 0) * inst2 E (var 0) (Syn.shift x)))
             (pw (var 0) (isP (var 0) * inst2 E (var 0) (Syn.shift x))) := by
        refine .orE (isP_01 (var 0)) ?_ ?_
        · have hzL : ((isP (var 0) ≐ zero) :: Δ) ⊢[PRAAx]
              isP (var 0) * blog (var 0) * inst2 E (var 0) (Syn.shift x) ≐ zero :=
            (congrMul (mul_eq_zero_of_left Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)
          have hzR : ((isP (var 0) ≐ zero) :: Δ) ⊢[PRAAx]
              isP (var 0) * inst2 E (var 0) (Syn.shift x) ≐ zero :=
            mul_eq_zero_of_left Prf.hyp0
          exact le_congr ((congrAp2 powF hzL (.eqRefl two)).eqTrans (pw_zero two)).eqSymm
            ((congrAp2 powF hzR (.eqRefl (var 0))).eqTrans (pw_zero (var 0))).eqSymm (le_refl one)
        · have hpr : ((isP (var 0) ≐ one) :: Δ) ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
          have hm1 : ((isP (var 0) ≐ one) :: Δ) ⊢[PRAAx] le one (var 0) :=
            le_trans Common.one_le_two hpr.andE₁
          have hb : ((isP (var 0) ≐ one) :: Δ) ⊢[PRAAx] le (pw two (blog (var 0))) (var 0) :=
            pw_blog_le hm1
          have hpow := pw_le_pw (inst2 E (var 0) (Syn.shift x)) hb
          have heL : ((isP (var 0) ≐ one) :: Δ) ⊢[PRAAx]
              isP (var 0) * blog (var 0) * inst2 E (var 0) (Syn.shift x) ≐
                blog (var 0) * inst2 E (var 0) (Syn.shift x) :=
            congrMul ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)
          have heR : ((isP (var 0) ≐ one) :: Δ) ⊢[PRAAx]
              isP (var 0) * inst2 E (var 0) (Syn.shift x) ≐ inst2 E (var 0) (Syn.shift x) :=
            (congrMul Prf.hyp0 (.eqRefl _)).eqTrans (one_mul _)
          exact le_congr ((congrAp2 powF heL (.eqRefl two)).eqTrans (pw_pow two _ _).eqSymm).eqSymm
            (congrAp2 powF heR (.eqRefl (var 0))).eqSymm hpow
      exact le_congr ((congrAp2 powF eL (.eqRefl two)).eqTrans (pw_add two _ _)).eqSymm
        eR.eqSymm (Common.mul_le_mul ih hfac)
  simpa only [Q_inv, subst_le, subst_ap2, two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, pw] using main

/-! ## Section 3: Archimedean Upper Bound vs Multi-Prime Divisibility Contradiction -/

/-- A divisor strictly larger than `D` forces `D = 0`. -/
theorem zero_of_dvd_lt_pos {M D : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hdvd : Γ ⊢[PRAAx] dvd M D) (hlt : Γ ⊢[PRAAx] lt D M) :
    Γ ⊢[PRAAx] D ≐ zero := by
  ipra_cases (zero_or_succ D) as [hz, hpos] with [hM, hdvd, hlt]
  · exact hz
  · exact .botE _ (le_lt_absurd _ (dvd_le' (Common.pos_of_one_le hM) hdvd hpos) hlt)

/-- **Determinant Vanishing Criterion**: if `p^{E(p)} ∣ D` for every prime `p < P`, `D < 2^{B_arch}`,
and `B_arch ≤ ∑_{p < P prime} blog(p) · E(p)`, then `D = 0`. -/
theorem det_zero_of_blog_divisibility_gt_arch (E : PTm 2) (P x D B_arch : PTm n)
    (hall : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶
      (isP (var 0) ≐ one) ⟶ dvd (pw (var 0) (inst2 E (var 0) (Syn.shift x))) (Syn.shift D)))
    (hD_arch : Γ ⊢[PRAAx] lt D (pw two B_arch))
    (hB : Γ ⊢[PRAAx] le B_arch (ap2 (sumF (primeBlogWeightBody E)) P x)) :
    Γ ⊢[PRAAx] D ≐ zero := by
  let M := ap2 (prodF (primePowBody E)) P x
  have hM_dvd : Γ ⊢[PRAAx] dvd M D := multi_prime_pow_prod_dvd E P x D hall
  have hM_pos : Γ ⊢[PRAAx] le one M := Common.one_le_of_pos (primePowProd_pos E P x)
  have hM_ge : Γ ⊢[PRAAx] le (pw two B_arch) M :=
    le_trans (pw_le_pw_exp Common.one_le_two hB) (two_pow_blog_sum_le_prime_pow_prod E P x)
  exact zero_of_dvd_lt_pos hM_pos hM_dvd (lt_of_lt_of_le hD_arch hM_ge)

/-- **Nonzero Determinant vs Multi-Prime Divisibility Contradiction**: if `1 ≤ D`,
`∀ p < P prime, p^{E(p)} ∣ D`, `D < 2^{B_arch}`, and `B_arch ≤ ∑_{p < P prime} blog(p) · E(p)`,
then `⊥` follows in iPRA. -/
theorem contradiction_of_nonzero_det_and_prime_excess (E : PTm 2) (P x D B_arch : PTm n)
    (hD_pos : Γ ⊢[PRAAx] le one D)
    (hall : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶
      (isP (var 0) ≐ one) ⟶ dvd (pw (var 0) (inst2 E (var 0) (Syn.shift x))) (Syn.shift D)))
    (hD_arch : Γ ⊢[PRAAx] lt D (pw two B_arch))
    (hB : Γ ⊢[PRAAx] le B_arch (ap2 (sumF (primeBlogWeightBody E)) P x)) :
    Γ ⊢[PRAAx] Fm.bot :=
  lt_zero_absurd _ (le_congr (.eqRefl one) (det_zero_of_blog_divisibility_gt_arch E P x D B_arch hall hD_arch hB) hD_pos)

end LeanProofs.IPRA.Algebra.TwistedFrobeniusDeterminantContradiction
