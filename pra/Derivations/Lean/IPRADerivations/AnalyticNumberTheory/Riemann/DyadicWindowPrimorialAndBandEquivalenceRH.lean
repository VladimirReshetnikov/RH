import IPRADerivations.AnalyticNumberTheory.Riemann.PrimorialPrimePowerDefectAndThetaRH

/-!
# Equal-Width Dyadic Window Primorial, `blog(A·B)` Sandwich, and Bootstrapped `8.06 × 10^{15}` Cutoff

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/`
(zero `GRH/` file imports), building directly on `PrimorialPrimePowerDefectAndThetaRH`:

1. **Binary-Logarithm Product Sandwich for Positive Integers**:
   - `blog_add_le_blog_mul`: `blog A + blog B ≤ blog (A * B)` for `A, B ≥ 1`.
   - `blog_mul_le_blog_add_one`: `blog (A * B) ≤ blog A + blog B + 1`.
   - `absd_blog_mul_le_one`: `|blog (A * B) - (blog A + blog B)| ≤ 1` for `A, B ≥ 1`.

2. **Equal-Width Dyadic Window Primorial `windowPri N = ∏_{N < p ≤ 2N, p prime} p`**:
   - `windowPri_pos`: `windowPri N ≥ 1`.
   - `val_windowPri`: `v_q(windowPri N) = [N < q] · [q ≤ 2N]` for prime `q`.
   - `pri_two_mul_eq`: `pri (2 N) = pri N · windowPri N`.
   - `windowPri_dvd_central_binom`: `windowPri N ∣ binom (2 N) N` (via `BinomialLcm.window_dvd`).
   - `windowPri_le_four_pow`: `windowPri N ≤ 2^{2 N}` (via `CentralBinomial.central_upper`).
   - `blog_windowPri_le_two_mul` & `blog_pri_le_two_mul`.

3. **Equal-Width Prime-Band Equivalence & Bootstrapped Unconditional Cutoff (`n ≥ 8.064 × 10^{15}`)**:
   - `absd_blog_pri_double_le_band_gap`:
     `|blog(pri (2N)) - 2 · blog(pri N)| ≤ |blog(windowPri N) - blog(pri N)| + 1`.
   - `absd_le_max_of_le`: `a ≤ M ∧ b ≤ M → |a - b| ≤ M`.
   - `absd_blog_pri_double_le_two_mul_add_one`:
     `|blog(pri (2N)) - 2 · blog(pri N)| ≤ 2 N + 1` (4× sharper than `8 N`).
   - `pow_two_38_le_of_511k`, `pow_two_52_le_of_48600k`: fast factored proofs of
     `2^{38} ≤ 2 · 511,000²` and `2^{52} ≤ 2 · 48,600,000²`.
   - `primorial_band_gap_le_budget_stageA` (`511,000 ≤ rhRoot < 48,600,000`),
     `primorial_band_gap_le_budget_stageB` (`48,600,000 ≤ rhRoot < 89,800,000`).
   - `ultraRootRange := le (num 898 * num 100 * num 1000) rhRoot` (`rhRoot ≥ 89,800,000`,
     i.e., `n = t + 100 ≥ 8,064,040,000,000,000`).
   - `rh_of_ultra_primorial_band_gap` & `rh_of_classical_ultra_primorial_band_gap`:
     reduce `RiemannIPRA.RH` purely to the equal-width prime-band balance
     `|blog(windowPri rhCutoff) - blog(pri rhCutoff)| + 1 ≤ rhRoot · 63,992 · (1 + blog(2 rhCutoff))²`
     on `ultraRootRange`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.DyadicWindowPrimorialAndBandEquivalenceRH

open_ipra exports
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NaturalDistance
  (absd absd_le absd_congr absd_triangle)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (lcmu one_le_val_of_prime_le)
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm
  (dvd_of_all_val_le PE XE Pw PE_pos val_PE inst2_XE window_dvd cB inst2_cB)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimorialUpper
  (pri pri_pos val_pri pri_le sg_le1)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
  (blog blog_le_of_le_pw pw_blog_le lt_blog_all le_blog_of_pw_le le_one_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH
  (rhCutoff rhRoot largeRootRange)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PrimorialPrimePowerDefectAndThetaRH
  (blog_le_of_lt_pw_succ rh_of_large_primorial_blog_bounds)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.CentralBinomial (central_pos central_upper)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)

variable {k : ℕ} {Γ : List (Fm PTm k)}

-- ============================================================================
-- Section 1: Binary-logarithm product sandwich
-- ============================================================================

/-- `blog A + blog B ≤ blog (A * B)` for `A, B ≥ 1`. -/
theorem blog_add_le_blog_mul {A B : PTm k}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le (blog A + blog B) (blog (A * B)) :=
  le_blog_of_pw_le
    (le_congr (pw_add (num 2) (blog A) (blog B)).eqSymm (.eqRefl _)
      (Common.mul_le_mul (pw_blog_le hA) (pw_blog_le hB)))

/-- `blog (A * B) ≤ blog A + blog B + 1` for all `A, B`. -/
theorem blog_mul_le_blog_add_one (A B : PTm k) :
    Γ ⊢[PRAAx] le (blog (A * B)) (blog A + blog B + one) := by
  have h1 : Γ ⊢[PRAAx]
      le (A * B) (pw (num 2) (succ (blog A)) * B) :=
    mul_le_mul_right B (le_of_lt (lt_blog_all A))
  have h2 : Γ ⊢[PRAAx]
      lt (pw (num 2) (succ (blog A)) * B)
         (pw (num 2) (succ (blog A)) * pw (num 2) (succ (blog B))) :=
    Order.mul_lt_mul_left (pw_one_le le_one_two _) (lt_blog_all B)
  have hpow : Γ ⊢[PRAAx]
      pw (num 2) (succ (blog A)) * pw (num 2) (succ (blog B))
        ≐ pw (num 2) (succ (blog A + blog B + one)) :=
    (pw_add (num 2) (succ (blog A)) (succ (blog B))).eqSymm.eqTrans
      (congrAp2 powF (by ipra_ring :
        Γ ⊢[PRAAx] succ (blog A) + succ (blog B) ≐ succ (blog A + blog B + one))
        (.eqRefl (num 2)))
  exact blog_le_of_lt_pw_succ (lt_congr (.eqRefl _) hpow (lt_of_le_of_lt h1 h2))

/-- `|blog (A * B) - (blog A + blog B)| ≤ 1` for `A, B ≥ 1`. -/
theorem absd_blog_mul_le_one {A B : PTm k}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le (absd (blog (A * B)) (blog A + blog B)) one :=
  absd_le (blog_mul_le_blog_add_one A B)
    (le_trans (blog_add_le_blog_mul hA hB) (le_add_right _ _))

-- ============================================================================
-- Section 2: Equal-width dyadic window primorial ∏_{N < p ≤ 2N} p
-- ============================================================================

/-- Exponent indicator `[N < i]` over `0 = i`, `1 = N`. -/
abbrev winExp : PTm 2 := sg (monus (var 0) (var 1))

theorem inst2_winExp (i N : PTm k) : inst2 winExp i N = sg (monus i N) := by
  simp [inst2, winExp]

/-- Equal-width dyadic window primorial `∏_{N < p ≤ 2N, p prime} p`. -/
abbrev windowPri (N : PTm k) : PTm k :=
  ap2 (prodF (PE winExp)) (succ (num 2 * N)) N

/-- `windowPri N ≥ 1` for every `N`. -/
theorem windowPri_pos (N : PTm k) :
    Γ ⊢[PRAAx] windowPri N ≐ succ (pred (windowPri N)) :=
  PE_pos winExp (succ (num 2 * N)) N

/-- `v_q(windowPri N) = [N < q] · [q ≤ 2N]` for every prime `q`. -/
theorem val_windowPri {q : PTm k} (hq : Γ ⊢[PRAAx] prime q) (N : PTm k) :
    Γ ⊢[PRAAx] val q (windowPri N) ≐ sg (monus q N) * sg (monus (succ (num 2 * N)) q) := by
  have e := val_PE hq winExp (succ (num 2 * N)) N
  rw [inst2_XE, inst2_winExp] at e
  exact e.eqTrans (congrMul ((congrMul (Valuation.isP_of_prime hq) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _))

/-- Exact primorial dyadic factorization: `pri (2 N) = pri N · windowPri N`. -/
theorem pri_two_mul_eq (N : PTm k) :
    Γ ⊢[PRAAx] pri (num 2 * N) ≐ pri N * windowPri N := by
  have hval_eq : ∀ {m : ℕ} {Δ : List (Fm PTm m)} {q M : PTm m},
      (Δ ⊢[PRAAx] prime q) →
      (Δ ⊢[PRAAx] val q (pri (num 2 * M)) ≐ val q (pri M * windowPri M)) := by
    intro m Δ q M hq
    have hm := ValuationMul.val_mul hq (pri_pos M) (windowPri_pos M)
    refine (val_pri hq (num 2 * M)).eqTrans (.eqTrans ?_ hm.eqSymm)
    refine .eqTrans ?_ (congrAdd (val_pri hq M).eqSymm (val_windowPri hq M).eqSymm)
    refine .orE (lt_or_le (num 2 * M) q) ?_ ?_
    · have hlt : (lt (num 2 * M) q :: Δ) ⊢[PRAAx] lt (num 2 * M) q := Prf.hyp0
      have hMq : (lt (num 2 * M) q :: Δ) ⊢[PRAAx] lt M q :=
        lt_of_le_of_lt (by ipra_le 𝔞 M) hlt
      have hz0 := sg_le (a := succ (num 2 * M)) (b := q) hlt
      have hz1 := sg_le (a := succ M) (b := q) hMq
      exact hz0.eqTrans ((zero_add zero).eqSymm.eqTrans (congrAdd hz1.eqSymm (mul_eq_zero_of_right hz0).eqSymm))
    · let Δ1 : List (Fm PTm m) := le q (num 2 * M) :: Δ
      have hq2M : Δ1 ⊢[PRAAx] le q (num 2 * M) := Prf.hyp0
      have ho2 : Δ1 ⊢[PRAAx] sg (monus (succ (num 2 * M)) q) ≐ one :=
        sg_lt (Order.succ_le_succ hq2M)
      refine .orE (lt_or_le M q) ?_ ?_
      · have hMq : (lt M q :: Δ1) ⊢[PRAAx] lt M q := Prf.hyp0
        have hz1 := sg_le (a := succ M) (b := q) hMq
        have ho1 := sg_lt (a := M) (b := q) hMq
        exact ho2.wk.eqTrans ((zero_add one).eqSymm.eqTrans
          (congrAdd hz1.eqSymm ((congrMul ho1 ho2.wk).eqTrans (one_mul one)).eqSymm))
      · have hqM : (le q M :: Δ1) ⊢[PRAAx] le q M := Prf.hyp0
        have ho1 := sg_lt (a := q) (b := succ M) (Order.succ_le_succ hqM)
        have hz2 := sg_le (a := q) (b := M) hqM
        exact ho2.wk.eqTrans ((add_zero one).eqSymm.eqTrans
          (congrAdd ho1.eqSymm (mul_eq_zero_of_left hz2).eqSymm))
  have hd1 : Γ ⊢[PRAAx] dvd (pri (num 2 * N)) (pri N * windowPri N) := by
    refine dvd_of_all_val_le (pri_pos _) (Common.pos_mul (pri_pos N) (windowPri_pos N)) (.allI (.impI ?_))
    have hq : ((isP (var 0) ≐ one) :: Γ.map Fm.shift) ⊢[PRAAx] prime (var 0) :=
      Valuation.prime_of_isP Prf.hyp0
    have e1 : Syn.shift (pri (num 2 * N)) = pri (num 2 * Syn.shift N) := by simp [Syn.shift]
    have e2 : Syn.shift (pri N * windowPri N) = pri (Syn.shift N) * windowPri (Syn.shift N) := by
      simp [Syn.shift]
    rw [e1, e2]
    exact le_congr (hval_eq hq).eqSymm (.eqRefl _) (le_refl _)
  have hd2 : Γ ⊢[PRAAx] dvd (pri N * windowPri N) (pri (num 2 * N)) := by
    refine dvd_of_all_val_le (Common.pos_mul (pri_pos N) (windowPri_pos N)) (pri_pos _) (.allI (.impI ?_))
    have hq : ((isP (var 0) ≐ one) :: Γ.map Fm.shift) ⊢[PRAAx] prime (var 0) :=
      Valuation.prime_of_isP Prf.hyp0
    have e1 : Syn.shift (pri (num 2 * N)) = pri (num 2 * Syn.shift N) := by simp [Syn.shift]
    have e2 : Syn.shift (pri N * windowPri N) = pri (Syn.shift N) * windowPri (Syn.shift N) := by
      simp [Syn.shift]
    rw [e1, e2]
    exact le_congr (hval_eq hq) (.eqRefl _) (le_refl _)
  exact le_antisymm
    (dvd_le' (pri_pos _) hd1 (Common.pos_mul (pri_pos N) (windowPri_pos N)))
    (dvd_le' (Common.pos_mul (pri_pos N) (windowPri_pos N)) hd2 (pri_pos _))

/-- `windowPri N ∣ binom (2 N) N` via `BinomialLcm.window_dvd`. -/
theorem windowPri_dvd_central_binom (N : PTm k) :
    Γ ⊢[PRAAx] dvd (windowPri N) (binom (num 2 * N) N) := by
  have hsub : Γ ⊢[PRAAx] dvd (windowPri N) (Pw N) := by
    refine dvd_of_all_val_le (windowPri_pos N) (PE_pos cB (succ (num 2 * N)) N) (.allI (.impI ?_))
    let Δ : List (Fm PTm (k + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
    let Ns := Syn.shift N
    have hq : Δ ⊢[PRAAx] prime (var 0) := Valuation.prime_of_isP Prf.hyp0
    have ew : Syn.shift (windowPri N) = windowPri Ns := by simp [Ns, Syn.shift]
    have eP : Syn.shift (Pw N) = Pw Ns := by simp [Ns, Syn.shift]
    rw [ew, eP]
    have vp := val_PE hq cB (succ (num 2 * Ns)) Ns
    rw [inst2_XE, inst2_cB] at vp
    refine le_congr (val_windowPri hq Ns).eqSymm
      (vp.eqTrans (congrMul ((congrMul (Valuation.isP_of_prime hq) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _))).eqSymm ?_
    refine .orE (lt_or_le (num 2 * Ns) (var 0)) ?_ ?_
    · have hz := sg_le (Γ := lt (num 2 * Ns) (var 0) :: Δ) (a := succ (num 2 * Ns)) (b := var 0) Prf.hyp0
      exact le_congr (mul_eq_zero_of_right hz).eqSymm (.eqRefl _) (zero_le _)
    · let Δ1 : List (Fm PTm (k + 1)) := le (var 0) (num 2 * Ns) :: Δ
      have hq2N : Δ1 ⊢[PRAAx] le (var 0) (num 2 * Ns) := Prf.hyp0
      have ho2 : Δ1 ⊢[PRAAx] sg (monus (succ (num 2 * Ns)) (var 0)) ≐ one :=
        sg_lt (Order.succ_le_succ hq2N)
      refine .orE (lt_or_le Ns (var 0)) ?_ ?_
      · let Δ2 : List (Fm PTm (k + 1)) := lt Ns (var 0) :: Δ1
        have hNq : Δ2 ⊢[PRAAx] lt Ns (var 0) := Prf.hyp0
        have hv1 : Δ2 ⊢[PRAAx] le one (val (var 0) (lcmu (num 2 * Ns))) :=
          one_le_val_of_prime_le hq.wk.wk hq2N.wk
        have hlt_pw : Δ2 ⊢[PRAAx] lt Ns (pw (var 0) (val (var 0) (lcmu (num 2 * Ns)))) :=
          lt_of_lt_of_le hNq (le_base_pw hv1)
        have ho_lhs : Δ2 ⊢[PRAAx] sg (monus (var 0) Ns) * sg (monus (succ (num 2 * Ns)) (var 0)) ≐ one :=
          (congrMul (sg_lt hNq) ho2.wk).eqTrans (one_mul one)
        have ho_rhs : Δ2 ⊢[PRAAx] sg (monus (pw (var 0) (val (var 0) (lcmu (num 2 * Ns)))) Ns) *
            sg (monus (succ (num 2 * Ns)) (var 0)) ≐ one :=
          (congrMul (sg_lt hlt_pw) ho2.wk).eqTrans (one_mul one)
        exact le_congr ho_lhs.eqSymm ho_rhs.eqSymm (le_refl one)
      · have hz := sg_le (Γ := le (var 0) Ns :: Δ1) (a := var 0) (b := Ns) Prf.hyp0
        exact le_congr (mul_eq_zero_of_left hz).eqSymm (.eqRefl _) (zero_le _)
  have hcb : Γ ⊢[PRAAx] dvd (Pw N) (binom (two * N) N) := window_dvd N
  have e2 : Γ ⊢[PRAAx] two * N ≐ num 2 * N := by ipra_ring
  have hbeq : Γ ⊢[PRAAx] binom (two * N) N ≐ binom (num 2 * N) N :=
    congrAp2 quoF (congrAp2 factF e2 (.eqRefl zero))
      (congrMul (.eqRefl _) (congrAp2 factF (congrMonus e2 (.eqRefl N)) (.eqRefl zero)))
  exact dvd_trans_all hsub (dvd_congr hbeq hcb)

/-- `windowPri N ≤ 2^{2 N}` for every `N`. -/
theorem windowPri_le_four_pow (N : PTm k) :
    Γ ⊢[PRAAx] le (windowPri N) (pw (num 2) (num 2 * N)) :=
  le_trans (dvd_le' (windowPri_pos N) (windowPri_dvd_central_binom N)
      (Common.pos_of_one_le (central_pos N)))
    (central_upper N)

/-- `blog(windowPri N) ≤ 2 N`. -/
theorem blog_windowPri_le_two_mul (N : PTm k) :
    Γ ⊢[PRAAx] le (blog (windowPri N)) (num 2 * N) :=
  blog_le_of_le_pw (windowPri_le_four_pow N)

/-- `blog(pri N) ≤ 2 N`. -/
theorem blog_pri_le_two_mul (N : PTm k) :
    Γ ⊢[PRAAx] le (blog (pri N)) (num 2 * N) :=
  blog_le_of_le_pw (pri_le N)

-- ============================================================================
-- Section 3: Equal-width band equivalence and 8.06 × 10^{15} unconditional cutoff
-- ============================================================================

/-- `|blog(pri (2 N)) - 2 · blog(pri N)| ≤ |blog(windowPri N) - blog(pri N)| + 1`. -/
theorem absd_blog_pri_double_le_band_gap (N : PTm k) :
    Γ ⊢[PRAAx]
      le (absd (blog (pri (num 2 * N))) (blog (pri N) + blog (pri N)))
         (absd (blog (windowPri N)) (blog (pri N)) + one) := by
  have h1 : Γ ⊢[PRAAx]
      absd (blog (pri (num 2 * N))) (blog (pri N) + blog (pri N))
        ≐ absd (blog (pri N * windowPri N)) (blog (pri N) + blog (pri N)) :=
    absd_congr (congrAp1 PacketLanguage.logCode (pri_two_mul_eq N)) (.eqRefl _)
  have htri := absd_triangle (Γ := Γ)
    (blog (pri N * windowPri N))
    (blog (pri N) + blog (windowPri N))
    (blog (pri N) + blog (pri N))
  have hmul := absd_blog_mul_le_one (Γ := Γ)
    (Common.one_le_of_pos (pri_pos N))
    (Common.one_le_of_pos (windowPri_pos N))
  have hshift := Foundations.NaturalDistance.absd_add (Γ := Γ)
    (blog (pri N)) (blog (windowPri N)) (blog (pri N)) (blog (pri N))
  have hself : Γ ⊢[PRAAx] absd (blog (pri N)) (blog (pri N)) ≐ zero :=
    (congrAdd (monus_self _) (monus_self _)).eqTrans (zero_add zero)
  have h2 : Γ ⊢[PRAAx]
      le (absd (blog (pri N) + blog (windowPri N)) (blog (pri N) + blog (pri N)))
         (absd (blog (windowPri N)) (blog (pri N))) :=
    le_congr (.eqRefl _) ((congrAdd hself (.eqRefl _)).eqTrans (zero_add _)) hshift
  have hcomm : Γ ⊢[PRAAx]
      one + absd (blog (windowPri N)) (blog (pri N))
        ≐ absd (blog (windowPri N)) (blog (pri N)) + one :=
    add_comm _ _
  exact le_congr h1.eqSymm hcomm
    (le_trans htri (Common.add_le_add hmul h2))

/-- If both `a ≤ M` and `b ≤ M`, then `|a - b| ≤ M`. -/
theorem absd_le_max_of_le {a b M : PTm k}
    (ha : Γ ⊢[PRAAx] le a M) (hb : Γ ⊢[PRAAx] le b M) :
    Γ ⊢[PRAAx] le (absd a b) M :=
  absd_le (le_trans ha (le_add_left M b)) (le_trans hb (le_add_left M a))

/-- `|blog(pri (2 N)) - 2 · blog(pri N)| ≤ 2 N + 1` (4× sharper than `8 N`). -/
theorem absd_blog_pri_double_le_two_mul_add_one (N : PTm k) :
    Γ ⊢[PRAAx]
      le (absd (blog (pri (num 2 * N))) (blog (pri N) + blog (pri N)))
         (num 2 * N + one) :=
  le_trans (absd_blog_pri_double_le_band_gap N)
    (add_le_add_right one (absd_le_max_of_le (blog_windowPri_le_two_mul N) (blog_pri_le_two_mul N)))

/-- Fast factored proof of `2^{38} ≤ 2 · (511 · 1000)²`. -/
theorem pow_two_38_le_of_511k :
    Γ ⊢[PRAAx] le (pw (num 2) (num 38)) (num 2 * ((num 511 * num 1000) * (num 511 * num 1000))) := by
  have p10 : Γ ⊢[PRAAx] pw (num 2) (num 10) ≐ num 1024 := pw_numeral 2 10
  have p8 : Γ ⊢[PRAAx] pw (num 2) (num 8) ≐ num 256 := pw_numeral 2 8
  have p9 : Γ ⊢[PRAAx] pw (num 2) (num 9) ≐ num 512 := pw_numeral 2 9
  have h18 : Γ ⊢[PRAAx] pw (num 2) (num 18) ≐ num 256 * num 1024 :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (num 18 : PTm k) ≐ num 8 + num 10) (.eqRefl _)).eqTrans
      ((pw_add (num 2) (num 8) (num 10)).eqTrans (congrMul p8 p10))
  have h19 : Γ ⊢[PRAAx] pw (num 2) (num 19) ≐ num 512 * num 1024 :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (num 19 : PTm k) ≐ num 9 + num 10) (.eqRefl _)).eqTrans
      ((pw_add (num 2) (num 9) (num 10)).eqTrans (congrMul p9 p10))
  have h38 : Γ ⊢[PRAAx] pw (num 2) (num 38) ≐ num 2 * ((num 256 * num 1024) * (num 512 * num 1024)) :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (num 38 : PTm k) ≐ one + (num 18 + num 19)) (.eqRefl _)).eqTrans
      ((pw_add (num 2) one (num 18 + num 19)).eqTrans
        (congrMul (pw_one (num 2)) ((pw_add (num 2) (num 18) (num 19)).eqTrans (congrMul h18 h19))))
  have ha : Γ ⊢[PRAAx] le (num 256 * num 1024) (num 263 * num 1000) := by ipra_le 856
  have hb : Γ ⊢[PRAAx] le (num 512 * num 1024) (num 525 * num 1000) := by ipra_le 712
  have hc : Γ ⊢[PRAAx] le (num 263 * num 525) (num 511 * num 511) := by ipra_le 123046
  have hmid : Γ ⊢[PRAAx]
      le ((num 256 * num 1024) * (num 512 * num 1024))
         ((num 511 * num 1000) * (num 511 * num 1000)) :=
    le_trans (Common.mul_le_mul ha hb)
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (num 1000 * num 1000) hc))
  exact le_congr h38.eqSymm (.eqRefl _) (mul_le_mul_left (num 2) hmid)

/-- Fast factored proof of `2^{52} ≤ 2 · (486 · 100 · 1000)²`. -/
theorem pow_two_52_le_of_48600k :
    Γ ⊢[PRAAx]
      le (pw (num 2) (num 52))
         (num 2 * ((num 486 * num 100 * num 1000) * (num 486 * num 100 * num 1000))) := by
  have p10 : Γ ⊢[PRAAx] pw (num 2) (num 10) ≐ num 1024 := pw_numeral 2 10
  have p5 : Γ ⊢[PRAAx] pw (num 2) (num 5) ≐ num 32 := pw_numeral 2 5
  have p6 : Γ ⊢[PRAAx] pw (num 2) (num 6) ≐ num 64 := pw_numeral 2 6
  have h20 : Γ ⊢[PRAAx] pw (num 2) (num 20) ≐ num 1024 * num 1024 :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (num 20 : PTm k) ≐ num 10 + num 10) (.eqRefl _)).eqTrans
      ((pw_add (num 2) (num 10) (num 10)).eqTrans (congrMul p10 p10))
  have h25 : Γ ⊢[PRAAx] pw (num 2) (num 25) ≐ num 32 * (num 1024 * num 1024) :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (num 25 : PTm k) ≐ num 5 + num 20) (.eqRefl _)).eqTrans
      ((pw_add (num 2) (num 5) (num 20)).eqTrans (congrMul p5 h20))
  have h26 : Γ ⊢[PRAAx] pw (num 2) (num 26) ≐ num 64 * (num 1024 * num 1024) :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (num 26 : PTm k) ≐ num 6 + num 20) (.eqRefl _)).eqTrans
      ((pw_add (num 2) (num 6) (num 20)).eqTrans (congrMul p6 h20))
  have h52 : Γ ⊢[PRAAx]
      pw (num 2) (num 52)
        ≐ num 2 * ((num 32 * (num 1024 * num 1024)) * (num 64 * (num 1024 * num 1024))) :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (num 52 : PTm k) ≐ one + (num 25 + num 26)) (.eqRefl _)).eqTrans
      ((pw_add (num 2) one (num 25 + num 26)).eqTrans
        (congrMul (pw_one (num 2)) ((pw_add (num 2) (num 25) (num 26)).eqTrans (congrMul h25 h26))))
  have hM : Γ ⊢[PRAAx] le (num 1024 * num 1024) (num 1049 * num 1000) := by ipra_le 424
  have hA : Γ ⊢[PRAAx] le (num 32 * (num 1024 * num 1024)) (num 34 * num 1000 * num 1000) :=
    le_trans (mul_le_mul_left (num 32) hM)
      (le_congr (by ipra_ring) (by ipra_ring)
        (mul_le_mul_right (num 1000) (by ipra_le 432 : Γ ⊢[PRAAx] le (num 32 * num 1049) (num 34 * num 1000))))
  have hB : Γ ⊢[PRAAx] le (num 64 * (num 1024 * num 1024)) (num 68 * num 1000 * num 1000) :=
    le_trans (mul_le_mul_left (num 64) hM)
      (le_congr (by ipra_ring) (by ipra_ring)
        (mul_le_mul_right (num 1000) (by ipra_le 864 : Γ ⊢[PRAAx] le (num 64 * num 1049) (num 68 * num 1000))))
  have hC : Γ ⊢[PRAAx] le (num 34 * num 68 * num 100) (num 486 * num 486) := by ipra_le 4996
  have hmid : Γ ⊢[PRAAx]
      le ((num 32 * (num 1024 * num 1024)) * (num 64 * (num 1024 * num 1024)))
         ((num 486 * num 100 * num 1000) * (num 486 * num 100 * num 1000)) :=
    le_trans (Common.mul_le_mul hA hB)
      (le_congr (by ipra_ring) (by ipra_ring)
        (mul_le_mul_right (num 100 * num 1000 * (num 100 * num 1000)) hC))
  exact le_congr h52.eqSymm (.eqRefl _) (mul_le_mul_left (num 2) hmid)

private theorem two_cutoff_add_one_le_of_budget {Δ : List (Fm PTm 1)} {B : PTm 1}
    (hr1 : Δ ⊢[PRAAx] le one rhRoot)
    (hB : Δ ⊢[PRAAx] le B (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) * (num 1 + blog (num 2 * rhCutoff)))))
    (hroom : Δ ⊢[PRAAx] le (num 2 * rhRoot + num 5) B) :
    Δ ⊢[PRAAx]
      le (num 2 * rhCutoff + one)
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))) := by
  have hlt := lt_isqrt_succ_sq (Γ := Δ) rhCutoff
  have h1 : Δ ⊢[PRAAx] le (num 2 * rhCutoff + one) (rhRoot * (num 2 * rhRoot + num 5)) := by
    ipra_le 2 * sl hlt + sl hr1
  exact le_trans h1 (mul_le_mul_left rhRoot (le_trans hroom hB))

/-- Stage A: unconditional primorial doubling bound on `511,000 ≤ rhRoot < 48,600,000`. -/
theorem primorial_band_gap_le_budget_stageA
    {Δ : List (Fm PTm 1)}
    (hlo : Δ ⊢[PRAAx] le (num 511 * num 1000) rhRoot)
    (hhi : Δ ⊢[PRAAx] lt rhRoot (num 486 * num 100 * num 1000)) :
    Δ ⊢[PRAAx]
      le (num 2 * rhCutoff + one)
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))) := by
  have hr1 : Δ ⊢[PRAAx] le one rhRoot := le_trans (by ipra_le 510999) hlo
  have h2n : Δ ⊢[PRAAx] le (pw (num 2) (num 38)) (num 2 * rhCutoff) :=
    le_trans pow_two_38_le_of_511k
      (mul_le_mul_left (num 2) (le_trans (Common.mul_le_mul hlo hlo) (isqrt_le rhCutoff)))
  have hb38 : Δ ⊢[PRAAx] le (num 38) (blog (num 2 * rhCutoff)) := le_blog_of_pw_le h2n
  have hb39 : Δ ⊢[PRAAx] le (num 39) (num 1 + blog (num 2 * rhCutoff)) := by ipra_le sl hb38
  have hB : Δ ⊢[PRAAx]
      le (num 63992 * (num 39 * num 39))
         (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) * (num 1 + blog (num 2 * rhCutoff)))) :=
    mul_le_mul_left (num 63992) (Common.mul_le_mul hb39 hb39)
  have hroom : Δ ⊢[PRAAx] le (num 2 * rhRoot + num 5) (num 63992 * (num 39 * num 39)) := by
    ipra_le 2 * sl hhi + 131829
  exact two_cutoff_add_one_le_of_budget hr1 hB hroom

/-- Stage B: unconditional primorial doubling bound on `48,600,000 ≤ rhRoot < 89,800,000`. -/
theorem primorial_band_gap_le_budget_stageB
    {Δ : List (Fm PTm 1)}
    (hlo : Δ ⊢[PRAAx] le (num 486 * num 100 * num 1000) rhRoot)
    (hhi : Δ ⊢[PRAAx] lt rhRoot (num 898 * num 100 * num 1000)) :
    Δ ⊢[PRAAx]
      le (num 2 * rhCutoff + one)
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))) := by
  have hr1 : Δ ⊢[PRAAx] le one rhRoot := le_trans (by ipra_le 48599999) hlo
  have h2n : Δ ⊢[PRAAx] le (pw (num 2) (num 52)) (num 2 * rhCutoff) :=
    le_trans pow_two_52_le_of_48600k
      (mul_le_mul_left (num 2) (le_trans (Common.mul_le_mul hlo hlo) (isqrt_le rhCutoff)))
  have hb52 : Δ ⊢[PRAAx] le (num 52) (blog (num 2 * rhCutoff)) := le_blog_of_pw_le h2n
  have hb53 : Δ ⊢[PRAAx] le (num 53) (num 1 + blog (num 2 * rhCutoff)) := by ipra_le sl hb52
  have hB : Δ ⊢[PRAAx]
      le (num 63992 * (num 53 * num 53))
         (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) * (num 1 + blog (num 2 * rhCutoff)))) :=
    mul_le_mul_left (num 63992) (Common.mul_le_mul hb53 hb53)
  have hroom : Δ ⊢[PRAAx] le (num 2 * rhRoot + num 5) (num 63992 * (num 53 * num 53)) := by
    ipra_le 2 * sl hhi + 153525
  exact two_cutoff_add_one_le_of_budget hr1 hB hroom

/-- Bootstrapped large-root predicate: `isqrt(t + 100) ≥ 89,800,000`,
corresponding to `n = t + 100 ≥ 8,064,040,000,000,000`. -/
abbrev ultraRootRange : Fm PTm 1 := le (num 898 * num 100 * num 1000) rhRoot

/-- `RiemannIPRA.RH` purely from the equal-width prime-band balance
`|blog(windowPri n) - blog(pri n)| + 1 ≤ √n · 63,992 · (1 + b(2n))²`
on `ultraRootRange` (`n ≥ 8.064 × 10^{15}`). -/
theorem rh_of_ultra_primorial_band_gap
    (hband : ([ultraRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (blog (windowPri rhCutoff)) (blog (pri rhCutoff)) + one)
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let goal : Fm PTm 1 :=
    le (absd (blog (pri (num 2 * rhCutoff))) (blog (pri rhCutoff) + blog (pri rhCutoff)))
       (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
         (num 1 + blog (num 2 * rhCutoff)))))
  have hpri : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] goal := by
    refine .orE (lt_or_le rhRoot (num 486 * num 100 * num 1000)) ?_ ?_
    · exact le_trans (absd_blog_pri_double_le_two_mul_add_one rhCutoff)
        (primorial_band_gap_le_budget_stageA Prf.hyp1 Prf.hyp0)
    · refine .orE (lt_or_le rhRoot (num 898 * num 100 * num 1000)) ?_ ?_
      · exact le_trans (absd_blog_pri_double_le_two_mul_add_one rhCutoff)
          (primorial_band_gap_le_budget_stageB Prf.hyp1 Prf.hyp0)
      · exact le_trans (absd_blog_pri_double_le_band_gap rhCutoff)
          (Prf.impE (Prf.impI hband).wk.wk.wk Prf.hyp0)
  exact rh_of_large_primorial_blog_bounds hpri

/-- Classical-PRA version of `rh_of_ultra_primorial_band_gap`. -/
theorem rh_of_classical_ultra_primorial_band_gap
    (hband : ([ultraRootRange] : List (Fm PTm 1)) ⊢[CPRAAx]
      le (absd (blog (windowPri rhCutoff)) (blog (pri rhCutoff)) + one)
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let target : Fm PTm 1 :=
    le (absd (blog (windowPri rhCutoff)) (blog (pri rhCutoff)) + one)
       (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
         (num 1 + blog (num 2 * rhCutoff)))))
  exact rh_of_ultra_primorial_band_gap
    (Prf.impE (qf_conservative (φ := ultraRootRange ⟶ target) ⟨le_QF _ _, le_QF _ _⟩ (Prf.impI hband)).wk Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.DyadicWindowPrimorialAndBandEquivalenceRH
