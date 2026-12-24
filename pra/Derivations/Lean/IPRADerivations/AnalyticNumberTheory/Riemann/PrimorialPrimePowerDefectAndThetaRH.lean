import IPRADerivations.AnalyticNumberTheory.Riemann.ChebyshevLinearErrorAndPrimePowerRH
import IPRADerivations.AnalyticNumberTheory.Primes.Counting.PrimorialUpper

/-!
# Unconditional `ψ(x) - θ(x)` Prime-Power Defect and Pure Primorial Endpoints for `RiemannIPRA.RH`

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/`
(zero `GRH/` file imports), unconditionally discharging the higher-prime-power
defect between `lcmu N` (`e^{ψ(N)}`) and `pri N` (`e^{θ(N)} = ∏_{p ≤ N} p`):

1. **Primorial Lower Bound (`pri N ∣ lcmu N`)**:
   - `pri_dvd_lcmu`: `pri N ∣ lcmu N` via valuation comparison.
   - `pri_le_lcmu`: `pri N ≤ lcmu N`.
   - `blog_pri_le_blog_lcmu`: `blog(pri N) ≤ blog(lcmu N)`.

2. **Exact Higher-Prime-Power Factorization Bound (`lcmu N ∣ pri N · (pri (isqrt N))^{blog N}`)**:
   - `val_pow_eq`: `v_q(A^m) = m · v_q(A)` for prime `q` and `A ≥ 1`.
   - `val_lcmu_le_blog`: `v_q(lcmu N) ≤ blog N` for every prime `q`.
   - `lcmu_dvd_pri_mul_isqrt_pow`: `lcmu N ∣ pri N · (pri (isqrt N))^{blog N}`.
   - `lcmu_le_pri_mul_two_pow`: `lcmu N ≤ pri N · 2^{2 · isqrt N · blog N}`
     using `PrimorialUpper.pri_le`.

3. **Unconditional Dyadic `ψ - θ` Defect Bound**:
   - `blog_le_of_lt_pw_succ`: `A < 2^{E+1} → blog A ≤ E`.
   - `blog_lcmu_le_blog_pri_add`: `blog(lcmu N) ≤ blog(pri N) + 2 · isqrt N · blog N`.
   - `absd_blog_lcmu_pri_le`: `|blog(lcmu N) - blog(pri N)| ≤ 2 · isqrt N · blog N`.

4. **Square-Root Doubling & Pure Primorial (`θ`) Endpoints for `RiemannIPRA.RH`**:
   - `isqrt_two_mul_le_two_isqrt`: `3 ≤ isqrt N → isqrt(2 N) ≤ 2 · isqrt N`.
   - `lcmuPrice_splits_eight_and_63992`:
     `8 · √n · (1 + b(2n)) + √n · (63,992 · (1 + b(2n))²) ≤ lcmuPrice t`.
   - `rh_of_large_primorial_blog_bounds`: reduces `RiemannIPRA.RH` purely to the
     dyadic doubling bound for `blog(pri ·)` on `largeRootRange` with margin `63,992`.
   - `rh_of_scaled_primorial_linear_bounds` &
     `rh_of_classical_scaled_primorial_linear_bounds`: reduce `RiemannIPRA.RH` directly
     to a scaled linear Chebyshev approximation `|D · blog(pri X) - C · X| ≤ E` on
     `largeRootRange`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PrimorialPrimePowerDefectAndThetaRH

open_ipra exports
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NaturalDistance
  (absd absd_le le_absd_l le_absd_r absd_symm absd_congr absd_triangle absd_add)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP prime_of_isP pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto
  (lcmu lcmu_pos lcm_valuation pw_val_le_of_pos val_le_of_lt_pow
   one_le_val_of_prime_le val_zero_of_lt_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm (dvd_of_all_val_le)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimorialUpper
  (pri pri_pos val_pri pri_le sg_le1)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
  (cutoffTm blog blog_of_zero pw_blog_le lt_blog_all le_blog_of_pw_le blog_mono
   le_of_pw_two_lt_succ le_one_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH
  (lcmuPrice rhCutoff rhRoot largeRootRange allowPoly1
   lcmuForwardBits lcmuBackwardBits)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevLinearErrorAndPrimePowerRH
  (rh_of_large_lcmu_blog_bounds scaled_dyadic_double_absd_le)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)

variable {k : ℕ} {Γ : List (Fm PTm k)}

-- ============================================================================
-- Section 1: Primorial divides and bounds lcmu below
-- ============================================================================

/-- `pri N ∣ lcmu N` for every `N`. -/
theorem pri_dvd_lcmu (N : PTm k) : Γ ⊢[PRAAx] dvd (pri N) (lcmu N) := by
  refine dvd_of_all_val_le (pri_pos N) (lcmu_pos N) (.allI (.impI ?_))
  let Δ : List (Fm PTm (k + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have hpri_eq : Syn.shift (pri N) = pri (Syn.shift N) := by simp [Syn.shift]
  have hlcm_eq : Syn.shift (lcmu N) = lcmu (Syn.shift N) := by simp [Syn.shift]
  rw [hpri_eq, hlcm_eq]
  refine le_congr (val_pri hq (Syn.shift N)).eqSymm (.eqRefl _) ?_
  refine .orE (lt_or_le (Syn.shift N) (var 0)) ?_ ?_
  · exact le_congr (sg_le (a := succ (Syn.shift N)) (b := var 0) Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)
  · exact le_trans (sg_le1 _) (one_le_val_of_prime_le hq.wk Prf.hyp0)

/-- `pri N ≤ lcmu N` for every `N`. -/
theorem pri_le_lcmu (N : PTm k) : Γ ⊢[PRAAx] le (pri N) (lcmu N) :=
  dvd_le' (pri_pos N) (pri_dvd_lcmu N) (lcmu_pos N)

/-- `blog(pri N) ≤ blog(lcmu N)` for every `N`. -/
theorem blog_pri_le_blog_lcmu (N : PTm k) : Γ ⊢[PRAAx] le (blog (pri N)) (blog (lcmu N)) :=
  blog_mono (pri_le_lcmu N)

-- ============================================================================
-- Section 2: Exact higher-prime-power factorization bound
-- ============================================================================

/-- `v_q(A^m) = m · v_q(A)` for prime `q` and positive `A`. -/
theorem val_pow_eq {q A : PTm k} (hq : Γ ⊢[PRAAx] prime q)
    (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) (m : PTm k) :
    Γ ⊢[PRAAx] val q (pw A m) ≐ m * val q A := by
  let P : Fm PTm (k + 1) :=
    val (Syn.shift q) (pw (Syn.shift A) (var 0)) ≐ var 0 * val (Syn.shift q) (Syn.shift A)
  have h := qfIndUpTo (Γ := Γ) (P := P) m trivial
    (by
      have h0 : P.subst (Syn.inst zero) =
          (val q (pw A zero) ≐ zero * val q A) := by
        simp [P, Syn.subst_inst_shift]
      rw [h0]
      exact (ValuationMul.val_congr q (pw_zero A)).eqTrans
        ((ValuationMul.val_one (prime_two hq)).eqTrans (zero_mul _).eqSymm))
    (by
      refine .impI ?_
      let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift m) :: P :: Γ.map Fm.shift
      have hsr : P.subst (Syn.repl (succ (var 0))) =
          (val (Syn.shift q) (pw (Syn.shift A) (succ (var 0))) ≐
            succ (var 0) * val (Syn.shift q) (Syn.shift A)) := by
        simp [P, subst_repl_shift]
      rw [hsr]
      have hqs : Δ ⊢[PRAAx] prime (Syn.shift q) := by
        have hisP : Γ.map Fm.shift ⊢[PRAAx] isP (Syn.shift q) ≐ one := by
          simpa [Syn.shift, FactorVector.subst_isP] using Order.shift_eq (Valuation.isP_of_prime hq)
        exact ((Valuation.prime_of_isP hisP).wk : (P :: Γ.map Fm.shift) ⊢[PRAAx] _).wk
      have hAs : Δ ⊢[PRAAx] Syn.shift A ≐ succ (pred (Syn.shift A)) :=
        ((MobiusBounds.shift_pos hA).wk : (P :: Γ.map Fm.shift) ⊢[PRAAx] _).wk
      have hpos : Δ ⊢[PRAAx] pw (Syn.shift A) (var 0) ≐ succ (pred (pw (Syn.shift A) (var 0))) :=
        pw_pos' hAs (var 0)
      have hstep : Δ ⊢[PRAAx]
          val (Syn.shift q) (pw (Syn.shift A) (succ (var 0))) ≐
            val (Syn.shift q) (pw (Syn.shift A) (var 0)) + val (Syn.shift q) (Syn.shift A) :=
        (ValuationMul.val_congr (Syn.shift q) (pw_succ (Syn.shift A) (var 0))).eqTrans
          (ValuationMul.val_mul hqs hpos hAs)
      have hih : Δ ⊢[PRAAx]
          val (Syn.shift q) (pw (Syn.shift A) (var 0)) ≐ var 0 * val (Syn.shift q) (Syn.shift A) :=
        Prf.hyp1
      exact hstep.eqTrans ((congrAdd hih (.eqRefl _)).eqTrans (succ_mul _ _).eqSymm))
  have hm : P.subst (Syn.inst m) = (val q (pw A m) ≐ m * val q A) := by
    simp [P, Syn.subst_inst_shift]
  rwa [hm] at h

/-- `v_q(lcmu N) ≤ blog N` for every prime `q` and every `N`. -/
theorem val_lcmu_le_blog {q N : PTm k} (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] le (val q (lcmu N)) (blog N) := by
  let e := val q (lcmu N)
  refine .orE (zero_or_succ e) ?_ ?_
  · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
  · have hpe : ((e ≐ succ (pred e)) :: Γ) ⊢[PRAAx] le (pw q e) N :=
      pw_val_le_of_pos hq.wk Prf.hyp0
    exact le_blog_of_pw_le (le_trans (pw_le_pw e (prime_two hq.wk)) hpe)

/-- `lcmu N ∣ pri N · (pri (isqrt N))^{blog N}` for every `N`. -/
theorem lcmu_dvd_pri_mul_isqrt_pow (N : PTm k) :
    Γ ⊢[PRAAx] dvd (lcmu N) (pri N * pw (pri (isqrt N)) (blog N)) := by
  refine dvd_of_all_val_le (lcmu_pos N)
    (Common.pos_mul (pri_pos N) (pw_pos' (pri_pos (isqrt N)) (blog N))) (.allI (.impI ?_))
  let Δ : List (Fm PTm (k + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  let Ns := Syn.shift N
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have hlcm_eq : Syn.shift (lcmu N) = lcmu Ns := by simp [Ns, Syn.shift]
  have hrhs_eq : Syn.shift (pri N * pw (pri (isqrt N)) (blog N)) =
      pri Ns * pw (pri (isqrt Ns)) (blog Ns) := by simp [Ns, Syn.shift]
  rw [hlcm_eq, hrhs_eq]
  have hvmul : Δ ⊢[PRAAx]
      val (var 0) (pri Ns * pw (pri (isqrt Ns)) (blog Ns)) ≐
        val (var 0) (pri Ns) + val (var 0) (pw (pri (isqrt Ns)) (blog Ns)) :=
    ValuationMul.val_mul hq (pri_pos Ns) (pw_pos' (pri_pos (isqrt Ns)) (blog Ns))
  refine le_congr (.eqRefl _) hvmul.eqSymm ?_
  refine .orE (lt_or_le Ns (var 0)) ?_ ?_
  · exact le_congr (val_zero_of_lt_prime hq.wk Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)
  · let Δ1 : List (Fm PTm (k + 1)) := le (var 0) Ns :: Δ
    have hq1 : Δ1 ⊢[PRAAx] prime (var 0) := hq.wk
    have hqN : Δ1 ⊢[PRAAx] le (var 0) Ns := Prf.hyp0
    refine .orE (lt_or_le (isqrt Ns) (var 0)) ?_ ?_
    · -- `isqrt N < q ≤ N` implies `N < q²`, hence `v_q(lcmu N) ≤ 1 = v_q(pri N)`.
      let Δ2 : List (Fm PTm (k + 1)) := lt (isqrt Ns) (var 0) :: Δ1
      have hq2 : Δ2 ⊢[PRAAx] prime (var 0) := hq1.wk
      have hsr : Δ2 ⊢[PRAAx] le (isqrt Ns + one) (var 0) :=
        le_congr (succ_eq_add_one _) (.eqRefl _) Prf.hyp0
      have hsq : Δ2 ⊢[PRAAx] le ((isqrt Ns + one) * (isqrt Ns + one)) (var 0 * var 0) :=
        Common.mul_le_mul hsr hsr
      have hNlt : Δ2 ⊢[PRAAx] lt Ns (pw (var 0) (succ one)) :=
        lt_congr (.eqRefl _) (Common.pw_two (var 0)).eqSymm
          (lt_of_lt_of_le (lt_isqrt_succ_sq Ns) hsq)
      have hvle1 : Δ2 ⊢[PRAAx] le (val (var 0) (lcmu Ns)) one :=
        val_le_of_lt_pow hq2 hNlt
      have hvpri : Δ2 ⊢[PRAAx] val (var 0) (pri Ns) ≐ one :=
        (val_pri hq2 Ns).eqTrans (sg_lt (Order.succ_le_succ hqN.wk))
      exact le_trans (le_congr (.eqRefl _) hvpri.eqSymm hvle1) (le_add_right _ _)
    · -- `q ≤ isqrt N` implies `v_q(pri (isqrt N)) = 1`, hence `v_q(lcmu N) ≤ blog N`.
      let Δ2 : List (Fm PTm (k + 1)) := le (var 0) (isqrt Ns) :: Δ1
      have hq2 : Δ2 ⊢[PRAAx] prime (var 0) := hq1.wk
      have hvpri_r : Δ2 ⊢[PRAAx] val (var 0) (pri (isqrt Ns)) ≐ one :=
        (val_pri hq2 (isqrt Ns)).eqTrans (sg_lt (Order.succ_le_succ Prf.hyp0))
      have hvpow : Δ2 ⊢[PRAAx] val (var 0) (pw (pri (isqrt Ns)) (blog Ns)) ≐ blog Ns :=
        (val_pow_eq hq2 (pri_pos (isqrt Ns)) (blog Ns)).eqTrans
          ((congrMul (.eqRefl _) hvpri_r).eqTrans (Common.mul_one_right _))
      exact le_trans (le_congr (.eqRefl _) hvpow.eqSymm (val_lcmu_le_blog hq2)) (le_add_left _ _)

/-- `lcmu N ≤ pri N · 2^{2 · isqrt N · blog N}` for every `N`. -/
theorem lcmu_le_pri_mul_two_pow (N : PTm k) :
    Γ ⊢[PRAAx] le (lcmu N) (pri N * pw (num 2) (num 2 * isqrt N * blog N)) := by
  have hdvd : Γ ⊢[PRAAx] le (lcmu N) (pri N * pw (pri (isqrt N)) (blog N)) :=
    dvd_le' (lcmu_pos N) (lcmu_dvd_pri_mul_isqrt_pow N)
      (Common.pos_mul (pri_pos N) (pw_pos' (pri_pos (isqrt N)) (blog N)))
  have hpow : Γ ⊢[PRAAx]
      le (pw (pri (isqrt N)) (blog N)) (pw (num 2) (num 2 * isqrt N * blog N)) :=
    le_congr (.eqRefl _) (pw_pow (num 2) (num 2 * isqrt N) (blog N))
      (pw_le_pw (blog N) (pri_le (isqrt N)))
  exact le_trans hdvd (mul_le_mul_left (pri N) hpow)

-- ============================================================================
-- Section 3: Unconditional dyadic psi - theta defect bound
-- ============================================================================

/-- If `A < 2^{E + 1}`, then `blog A ≤ E`. -/
theorem blog_le_of_lt_pw_succ {A E : PTm k}
    (h : Γ ⊢[PRAAx] lt A (pw (num 2) (succ E))) :
    Γ ⊢[PRAAx] le (blog A) E := by
  refine .orE (zero_or_succ A) ?_ ?_
  · exact le_congr (blog_of_zero Prf.hyp0).eqSymm (.eqRefl _) (zero_le E)
  · have h1 : ((A ≐ succ (pred A)) :: Γ) ⊢[PRAAx] le one A := Common.one_le_of_pos Prf.hyp0
    exact le_of_pw_two_lt_succ (lt_of_le_of_lt (pw_blog_le h1) h.wk)

/-- `blog(lcmu N) ≤ blog(pri N) + 2 · isqrt N · blog N` for every `N`. -/
theorem blog_lcmu_le_blog_pri_add (N : PTm k) :
    Γ ⊢[PRAAx] le (blog (lcmu N)) (blog (pri N) + num 2 * isqrt N * blog N) := by
  have hmul : Γ ⊢[PRAAx]
      lt (pri N * pw (num 2) (num 2 * isqrt N * blog N))
         (pw (num 2) (succ (blog (pri N))) * pw (num 2) (num 2 * isqrt N * blog N)) :=
    Order.mul_lt_mul_right (pw_one_le le_one_two _) (lt_blog_all (pri N))
  have hadd : Γ ⊢[PRAAx]
      pw (num 2) (succ (blog (pri N))) * pw (num 2) (num 2 * isqrt N * blog N)
        ≐ pw (num 2) (succ (blog (pri N) + num 2 * isqrt N * blog N)) :=
    (pw_add (num 2) (succ (blog (pri N))) (num 2 * isqrt N * blog N)).eqSymm.eqTrans
      (congrAp2 powF (succ_add (blog (pri N)) (num 2 * isqrt N * blog N)) (.eqRefl (num 2)))
  exact blog_le_of_lt_pw_succ
    (lt_of_le_of_lt (lcmu_le_pri_mul_two_pow N) (lt_congr (.eqRefl _) hadd hmul))

/-- Unconditional `ψ - θ` defect bound in binary-log coordinates:
`|blog(lcmu N) - blog(pri N)| ≤ 2 · isqrt N · blog N`. -/
theorem absd_blog_lcmu_pri_le (N : PTm k) :
    Γ ⊢[PRAAx] le (absd (blog (lcmu N)) (blog (pri N))) (num 2 * isqrt N * blog N) :=
  absd_le (blog_lcmu_le_blog_pri_add N)
    (le_trans (blog_pri_le_blog_lcmu N) (le_add_right _ _))

-- ============================================================================
-- Section 4: Square-root doubling and pure primorial (theta) RH endpoints
-- ============================================================================

/-- For `isqrt N ≥ 3`, `isqrt(2 N) ≤ 2 · isqrt N`. -/
theorem isqrt_two_mul_le_two_isqrt {N : PTm k}
    (hr : Γ ⊢[PRAAx] le (num 3) (isqrt N)) :
    Γ ⊢[PRAAx] le (isqrt (num 2 * N)) (num 2 * isqrt N) := by
  refine .orE (lt_or_le (isqrt (num 2 * N)) (num 2 * isqrt N)) (le_of_lt Prf.hyp0) ?_
  let Δ : List (Fm PTm k) := le (num 2 * isqrt N) (isqrt (num 2 * N)) :: Γ
  have hge : Δ ⊢[PRAAx] le (num 2 * isqrt N) (isqrt (num 2 * N)) := Prf.hyp0
  have hsq_lo : Δ ⊢[PRAAx] le ((num 2 * isqrt N) * (num 2 * isqrt N)) (num 2 * N) :=
    le_trans (Common.mul_le_mul hge hge) (isqrt_le (num 2 * N))
  have hN_hi : Δ ⊢[PRAAx] lt (num 2 * N) (num 2 * ((isqrt N + one) * (isqrt N + one))) :=
    Order.mul_lt_mul_left (by ipra_le 1) (lt_isqrt_succ_sq N)
  have hbad : Δ ⊢[PRAAx] lt ((num 2 * isqrt N) * (num 2 * isqrt N))
      (num 2 * ((isqrt N + one) * (isqrt N + one))) :=
    lt_of_le_of_lt hsq_lo hN_hi
  have hcontra : Δ ⊢[PRAAx] le (num 2 * ((isqrt N + one) * (isqrt N + one)))
      ((num 2 * isqrt N) * (num 2 * isqrt N)) := by
    have hr' : Δ ⊢[PRAAx] le (num 3) (isqrt N) := hr.wk
    ipra_le (2 * 𝔞 (isqrt N) + 2) * sl hr' + 4
  exact le_lt_absurd _ hcontra hbad

/-- Splits `lcmuPrice t = 64,000 · √n · (1 + b(2n))²` into `8 · √n · (1 + b(2n))` for the
unconditional `ψ - θ` defect plus `63,992 · √n · (1 + b(2n))²` for `pri` (`θ`). -/
theorem lcmuPrice_splits_eight_and_63992 (t : PTm k) :
    Γ ⊢[PRAAx]
      le (num 8 * isqrt (cutoffTm t) * (num 1 + blog (num 2 * cutoffTm t)) +
          isqrt (cutoffTm t) *
            (num 63992 * ((num 1 + blog (num 2 * cutoffTm t)) *
              (num 1 + blog (num 2 * cutoffTm t)))))
         (lcmuPrice t) := by
  have hL : Γ ⊢[PRAAx] le (num 1) (num 1 + blog (num 2 * cutoffTm t)) :=
    le_add_right _ _
  have hLsq : Γ ⊢[PRAAx]
      le (num 1 + blog (num 2 * cutoffTm t))
         ((num 1 + blog (num 2 * cutoffTm t)) * (num 1 + blog (num 2 * cutoffTm t))) :=
    le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left (num 1 + blog (num 2 * cutoffTm t)) hL)
  have hterm : Γ ⊢[PRAAx]
      le (num 8 * isqrt (cutoffTm t) * (num 1 + blog (num 2 * cutoffTm t)))
         (num 8 * isqrt (cutoffTm t) *
           ((num 1 + blog (num 2 * cutoffTm t)) * (num 1 + blog (num 2 * cutoffTm t)))) :=
    mul_le_mul_left _ hLsq
  have hsum := add_le_add_right
    (isqrt (cutoffTm t) *
      (num 63992 * ((num 1 + blog (num 2 * cutoffTm t)) *
        (num 1 + blog (num 2 * cutoffTm t)))))
    hterm
  have hrhs : Γ ⊢[PRAAx]
      num 8 * isqrt (cutoffTm t) *
          ((num 1 + blog (num 2 * cutoffTm t)) * (num 1 + blog (num 2 * cutoffTm t))) +
        isqrt (cutoffTm t) *
          (num 63992 * ((num 1 + blog (num 2 * cutoffTm t)) *
            (num 1 + blog (num 2 * cutoffTm t))))
        ≐ lcmuPrice t := by
    unfold lcmuPrice allowPoly1
    ipra_ring
  exact le_congr (.eqRefl _) hrhs hsum

/-- `RiemannIPRA.RH` purely from the dyadic doubling bound for `blog(pri ·)` on
`largeRootRange` with margin `63,992 · √n · (1 + b(2n))²`. All higher-prime-power
(`lcmu` vs `pri`) defects are discharged unconditionally inside iPRA. -/
theorem rh_of_large_primorial_blog_bounds
    (hpri : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (blog (pri (num 2 * rhCutoff))) (blog (pri rhCutoff) + blog (pri rhCutoff)))
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  have hr3 : Δ ⊢[PRAAx] le (num 3) rhRoot :=
    le_trans (by ipra_le 510997) Prf.hyp0
  have hr2 : Δ ⊢[PRAAx] le (isqrt (num 2 * rhCutoff)) (num 2 * rhRoot) :=
    isqrt_two_mul_le_two_isqrt hr3
  have hbmono : Δ ⊢[PRAAx] le (blog rhCutoff) (blog (num 2 * rhCutoff)) :=
    blog_mono (by ipra_le 𝔞 rhCutoff)
  have hdef_lo : Δ ⊢[PRAAx]
      le (absd (blog (lcmu rhCutoff)) (blog (pri rhCutoff)))
         (num 2 * rhRoot * (num 1 + blog (num 2 * rhCutoff))) :=
    le_trans (absd_blog_lcmu_pri_le rhCutoff)
      (mul_le_mul_left (num 2 * rhRoot) (le_trans hbmono (le_add_left _ _)))
  have hdef_hi : Δ ⊢[PRAAx]
      le (absd (blog (lcmu (num 2 * rhCutoff))) (blog (pri (num 2 * rhCutoff))))
         (num 4 * rhRoot * (num 1 + blog (num 2 * rhCutoff))) := by
    have h1 := absd_blog_lcmu_pri_le (Γ := Δ) (num 2 * rhCutoff)
    have h2 : Δ ⊢[PRAAx]
        le (num 2 * isqrt (num 2 * rhCutoff) * blog (num 2 * rhCutoff))
           (num 2 * (num 2 * rhRoot) * (num 1 + blog (num 2 * rhCutoff))) :=
      Common.mul_le_mul (mul_le_mul_left (num 2) hr2) (le_add_left _ _)
    have h3 : Δ ⊢[PRAAx]
        num 2 * (num 2 * rhRoot) * (num 1 + blog (num 2 * rhCutoff))
          ≐ num 4 * rhRoot * (num 1 + blog (num 2 * rhCutoff)) := by ipra_ring
    exact le_trans h1 (le_congr (.eqRefl _) h3 h2)
  have h2def : Δ ⊢[PRAAx]
      le (absd (blog (pri rhCutoff) + blog (pri rhCutoff))
               (blog (lcmu rhCutoff) + blog (lcmu rhCutoff)))
         (num 4 * rhRoot * (num 1 + blog (num 2 * rhCutoff))) := by
    have hsym := absd_symm (Γ := Δ) (blog (lcmu rhCutoff)) (blog (pri rhCutoff))
    have h1 := Foundations.NaturalDistance.absd_add (Γ := Δ)
      (blog (pri rhCutoff)) (blog (pri rhCutoff))
      (blog (lcmu rhCutoff)) (blog (lcmu rhCutoff))
    have h2 : Δ ⊢[PRAAx]
        absd (blog (pri rhCutoff)) (blog (lcmu rhCutoff)) +
          absd (blog (pri rhCutoff)) (blog (lcmu rhCutoff))
          ≐ absd (blog (lcmu rhCutoff)) (blog (pri rhCutoff)) +
            absd (blog (lcmu rhCutoff)) (blog (pri rhCutoff)) :=
      congrAdd hsym.eqSymm hsym.eqSymm
    have h3 : Δ ⊢[PRAAx]
        num 2 * rhRoot * (num 1 + blog (num 2 * rhCutoff)) +
          num 2 * rhRoot * (num 1 + blog (num 2 * rhCutoff))
          ≐ num 4 * rhRoot * (num 1 + blog (num 2 * rhCutoff)) := by ipra_ring
    exact le_trans (le_congr (.eqRefl _) h2 h1)
      (le_congr (.eqRefl _) h3 (Common.add_le_add hdef_lo hdef_lo))
  have htri1 := absd_triangle (Γ := Δ)
    (blog (lcmu (num 2 * rhCutoff))) (blog (pri (num 2 * rhCutoff)))
    (blog (lcmu rhCutoff) + blog (lcmu rhCutoff))
  have htri2 := absd_triangle (Γ := Δ)
    (blog (pri (num 2 * rhCutoff))) (blog (pri rhCutoff) + blog (pri rhCutoff))
    (blog (lcmu rhCutoff) + blog (lcmu rhCutoff))
  have hrearr : Δ ⊢[PRAAx]
      num 4 * rhRoot * (num 1 + blog (num 2 * rhCutoff)) +
        (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
          (num 1 + blog (num 2 * rhCutoff)))) +
        num 4 * rhRoot * (num 1 + blog (num 2 * rhCutoff)))
        ≐ num 8 * rhRoot * (num 1 + blog (num 2 * rhCutoff)) +
          rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
            (num 1 + blog (num 2 * rhCutoff)))) := by ipra_ring
  have htotal : Δ ⊢[PRAAx]
      le (absd (blog (lcmu (num 2 * rhCutoff))) (blog (lcmu rhCutoff) + blog (lcmu rhCutoff)))
         (lcmuPrice (var 0)) :=
    le_trans (le_trans htri1 (Common.add_le_add hdef_hi
      (le_trans htri2 (Common.add_le_add hpri h2def))))
      (le_congr hrearr.eqSymm (.eqRefl _) (lcmuPrice_splits_eight_and_63992 (var 0)))
  have hfwd : Δ ⊢[PRAAx] lcmuForwardBits :=
    le_trans (le_absd_l _ _) (add_le_add_left _ htotal)
  have hbwd : Δ ⊢[PRAAx] lcmuBackwardBits :=
    le_trans (le_absd_r _ _) (add_le_add_left _ htotal)
  exact rh_of_large_lcmu_blog_bounds (.impI hfwd) (.impI hbwd)

/-- `RiemannIPRA.RH` from a scaled linear Chebyshev approximation for `blog(pri ·)`
(`θ`) on `largeRootRange` within `63,992 · √n · (1 + b(2n))²`. -/
theorem rh_of_scaled_primorial_linear_bounds (C D E_lo E_hi : PTm 1)
    (hD : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] le one D)
    (hlo : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (D * blog (pri rhCutoff)) (C * rhCutoff)) E_lo)
    (hhi : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (D * blog (pri (num 2 * rhCutoff))) (C * (num 2 * rhCutoff))) E_hi)
    (hbud : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (E_hi + num 2 * E_lo)
         (D * (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  have hhi' : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (D * blog (pri (num 2 * rhCutoff))) (num 2 * (C * rhCutoff))) E_hi :=
    le_congr (absd_congr (.eqRefl _) (by ipra_ring :
      ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
        C * (num 2 * rhCutoff) ≐ num 2 * (C * rhCutoff)))
      (.eqRefl E_hi) hhi
  have hpri : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (blog (pri (num 2 * rhCutoff))) (blog (pri rhCutoff) + blog (pri rhCutoff)))
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))) :=
    mul_le_cancel_at (Common.pos_of_one_le hD)
      (le_trans (scaled_dyadic_double_absd_le hhi' hlo) hbud)
  exact rh_of_large_primorial_blog_bounds hpri

/-- Classical-PRA version of `rh_of_scaled_primorial_linear_bounds`. -/
theorem rh_of_classical_scaled_primorial_linear_bounds (C D E_lo E_hi : PTm 1)
    (hD : ([largeRootRange] : List (Fm PTm 1)) ⊢[CPRAAx] le one D)
    (hlo : ([largeRootRange] : List (Fm PTm 1)) ⊢[CPRAAx]
      le (absd (D * blog (pri rhCutoff)) (C * rhCutoff)) E_lo)
    (hhi : ([largeRootRange] : List (Fm PTm 1)) ⊢[CPRAAx]
      le (absd (D * blog (pri (num 2 * rhCutoff))) (C * (num 2 * rhCutoff))) E_hi)
    (hbud : ([largeRootRange] : List (Fm PTm 1)) ⊢[CPRAAx]
      le (E_hi + num 2 * E_lo)
         (D * (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  have lift : ∀ {a b : PTm 1},
      (([largeRootRange] : List (Fm PTm 1)) ⊢[CPRAAx] le a b) →
      (([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] le a b) := fun {a b} h =>
    Prf.impE (qf_conservative (φ := largeRootRange ⟶ le a b) ⟨le_QF _ _, le_QF _ _⟩ (.impI h)).wk Prf.hyp0
  exact rh_of_scaled_primorial_linear_bounds C D E_lo E_hi
    (lift hD) (lift hlo) (lift hhi) (lift hbud)

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PrimorialPrimePowerDefectAndThetaRH
