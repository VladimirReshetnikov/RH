import IPRADerivations.AnalyticNumberTheory.Riemann.FactorialTailDivisibilityAndHigherPowerDischargeRH

/-!
# Arbitrary-Window Primorial Straddling and Asymptotically Exact Short-Window `RiemannIPRA.RH` Endpoints

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/`
(zero `GRH/` file imports), generalizing the dyadic primorial sandwich to
arbitrary reciprocal windows `(A, B)` (`1 ≤ A ≤ B`) and straddling `rhCutoff`
and `2 * rhCutoff` with short windows of width `H = rhRoot = isqrt rhCutoff`
so both sides of the resulting `RiemannIPRA.RH` criterion share the exact
leading asymptotic `4 H X / ln 2`:

1. **Arbitrary-Window Primorial Monotonicity & Power Sandwich (`1 ≤ A ≤ B`)**:
   - `pri_dvd_pri_of_le`, `pri_le_pri_of_le`
   - `width_general_low`: for `1 ≤ A` and `q ≤ A`, `width A B q = B ∸ A`
   - `width_general_le`: for `1 ≤ A`, `width A B q ≤ B ∸ A`
   - `pri_pow_dvd_general_prime_window` & `general_prime_window_dvd_pri_pow`
   - `pri_pow_dvd_primorialLayers` & `primorialLayers_dvd_pri_pow`
   - `pri_pow_le_general_prime_window` & `general_prime_window_le_pri_pow`
   - `blog_general_prime_window_lower` & `blog_general_prime_window_upper`

2. **Short-Window Straddling Brackets around `X` (`1 ≤ H`, `H < X`)**:
   - `short_window_blog_pri_lower`: `blog Q_prime(X ∸ H, X) ≤ H · (blog (pri X) + 1)`
   - `short_window_blog_pri_upper`: `H · blog (pri X) ≤ blog Q_prime(X, X + H)`

3. **Asymptotically Exact Short-Window `RiemannIPRA.RH` Endpoints**:
   - `rhRoot_lt_rhCutoff` & `two_rhRoot_lt_two_rhCutoff` on `largeRootRange`
   - `rh_of_short_reciprocal_window_bounds`: compares `Q_prime(2X, 2X+2H)` against
     `4 · Q_prime(X ∸ H, X)` and `4 · Q_prime(X, X+H)` against `Q_prime(2X ∸ 2H, 2X)`.
   - `rh_of_short_window_exact_factorial_bounds`: lifts both inequalities via
     `blog_fact_dyadic_sandwich` and `unweighted_prime_window_eq_primorial_layers`
     to the four exact 4-factor factorial/LCM/higher/excess decompositions.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ShortWindowPrimorialStraddlingAndExactRH

open_ipra exports
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.NaturalDistance (absd_le)
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT maxT_eq_left le_maxT_l)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP prime_of_isP pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm (dvd_of_all_val_le)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimorialUpper (pri pri_pos val_pri)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
  (width projectedProduct projected_positive primeOnlyProfile higherOnlyProfile
   excessOnlyProfile prime_only_profile_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (logCode)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH (rhCutoff rhRoot largeRootRange)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PrimorialPrimePowerDefectAndThetaRH
  (val_pow_eq rh_of_large_primorial_blog_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ReciprocalWindowPrimorialLayersRH
  (unitWeight blog_mul_le_blog_pw blog_pw_le_mul_succ_blog)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ExactFactorialWindowAndPrimorialLayersRH
  (lcmLayersProduct primorialLayers projectedProduct_unitWeight_pos
   val_projectedProduct_unitWeight_le val_projectedProduct_unitWeight_gt
   unweighted_prime_window_eq_primorial_layers blog_fact_dyadic_sandwich)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.FactorialTailDivisibilityAndHigherPowerDischargeRH
  (excessTail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_of_pos' {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] le one a :=
  le_congr (.eqRefl one) h.eqSymm (Common.one_le_succ (pred a))

-- ============================================================================
-- Section 1: Arbitrary-window primorial monotonicity & power sandwich
-- ============================================================================

/-- If `A ≤ B`, then `pri A ∣ pri B`. -/
theorem pri_dvd_pri_of_le {A B : PTm n} (h : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] dvd (pri A) (pri B) := by
  refine dvd_of_all_val_le (pri_pos A) (pri_pos B) (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  let As := Syn.shift A
  let Bs := Syn.shift B
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have hab : Δ ⊢[PRAAx] le As Bs := (Order.shift_le h).wk
  have hl_eq : Syn.shift (pri A) = pri As := by simp [As, Syn.shift]
  have hr_eq : Syn.shift (pri B) = pri Bs := by simp [Bs, Syn.shift]
  rw [hl_eq, hr_eq]
  refine le_congr (val_pri hq As).eqSymm (val_pri hq Bs).eqSymm ?_
  ipra_cases (lt_or_le As (var 0)) as [big, small] with [hq, hab]
  · exact le_congr (Totatives.sg_le (show _ ⊢[PRAAx] le (succ As) (var 0) from big)).eqSymm
      (.eqRefl _) (zero_le _)
  · have hqB := le_trans small hab
    exact le_congr (Totatives.sg_lt (Order.lt_succ_of_le small)).eqSymm
      (Totatives.sg_lt (Order.lt_succ_of_le hqB)).eqSymm (le_refl one)

/-- If `A ≤ B`, then `pri A ≤ pri B`. -/
theorem pri_le_pri_of_le {A B : PTm n} (h : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] le (pri A) (pri B) :=
  dvd_le_of_pos (pri_dvd_pri_of_le h) (pri_pos B)

/-- For `1 ≤ A` and `q ≤ A`, the window multiplicity is exact: `width A B q = B ∸ A`. -/
theorem width_general_low (A B q : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hq : Γ ⊢[PRAAx] le q A) :
    Γ ⊢[PRAAx] width A B q ≐ monus B A := by
  unfold width
  have hmax := maxT_eq_left hq
  have hquo := Division.quo_eq_mul (Common.pos_of_one_le ha) (.eqRefl (A * B))
  exact congrMonus ((congrAp2 quoF (.eqRefl (A * B)) hmax).eqTrans hquo) (.eqRefl A)

/-- For `1 ≤ A`, every window multiplicity satisfies `width A B q ≤ B ∸ A`. -/
theorem width_general_le (A B q : PTm n) (ha : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (width A B q) (monus B A) := by
  unfold width
  have hmax : Γ ⊢[PRAAx] le A (maxT A q) := le_maxT_l A q
  have hpos : Γ ⊢[PRAAx] maxT A q ≐ succ (pred (maxT A q)) :=
    Common.pos_of_one_le (le_trans ha hmax)
  have hquo : Γ ⊢[PRAAx] le (quo (A * B) (maxT A q)) B :=
    Common.mul_cancel_le ha (le_trans (mul_le_mul_right _ hmax) (Division.mul_quo_le hpos))
  ipra_cases (le_total A (quo (A * B) (maxT A q))) as [geA, ltA] with [hquo]
  · exact le_of_add_le_add_right (c := A)
      (le_congr ((eq_add_of_le geA).eqTrans (add_comm A _))
        ((eq_add_of_le (le_trans geA hquo)).eqTrans (add_comm A _)) hquo)
  · exact le_congr ltA.eqSymm (.eqRefl _) (zero_le _)

/-- Lower divisibility: `(pri A)^{B ∸ A} ∣ Q_prime(A, B)` for `1 ≤ A ≤ B`. -/
theorem pri_pow_dvd_general_prime_window (A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] dvd (pw (pri A) (monus B A))
      (projectedProduct unitWeight primeOnlyProfile A B zero) := by
  have hL_pos := pw_pos' (pri_pos (Γ := Γ) A) (monus B A)
  have hR_pos := projectedProduct_unitWeight_pos (Γ := Γ) primeOnlyProfile A B
  refine dvd_of_all_val_le hL_pos hR_pos (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  let As := Syn.shift A
  let Bs := Syn.shift B
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have has : Δ ⊢[PRAAx] le one As := by
    simpa only [As, Syn.shift, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      using (Order.shift_le ha).wk
  have habs : Δ ⊢[PRAAx] le As Bs := (Order.shift_le hab).wk
  have hl_eq : Syn.shift (pw (pri A) (monus B A)) = pw (pri As) (monus Bs As) := by
    simp [As, Bs, Syn.shift, pw]
  have hr_eq : Syn.shift (projectedProduct unitWeight primeOnlyProfile A B zero) =
      projectedProduct unitWeight primeOnlyProfile As Bs zero := by
    simp [As, Bs, Syn.shift, projectedProduct, unitWeight, subst_ap2, subst_pairT]
  rw [hl_eq, hr_eq]
  have hvl : Δ ⊢[PRAAx] val (var 0) (pw (pri As) (monus Bs As)) ≐
      monus Bs As * sg (monus (succ As) (var 0)) :=
    (val_pow_eq hq (pri_pos As) (monus Bs As)).eqTrans
      (congrMul (.eqRefl _) (val_pri hq As))
  refine le_congr hvl.eqSymm (.eqRefl _) ?_
  ipra_cases (lt_or_le As (var 0)) as [big, small] with [hq, has, habs]
  · have h0 : _ ⊢[PRAAx] monus Bs As * sg (monus (succ As) (var 0)) ≐ zero :=
      (congrMul (.eqRefl _) (Totatives.sg_le big)).eqTrans (mul_zero _)
    exact le_congr h0.eqSymm (.eqRefl _) (zero_le _)
  · have hqB := le_trans small habs
    have hvr := (val_projectedProduct_unitWeight_le primeOnlyProfile As Bs (var 0) hq hqB).eqTrans
      ((prime_only_profile_at As Bs (var 0)).eqTrans (width_general_low As Bs (var 0) has small))
    have hsg1 : _ ⊢[PRAAx] monus Bs As * sg (monus (succ As) (var 0)) ≐ monus Bs As :=
      (congrMul (.eqRefl _) (Totatives.sg_lt (Order.lt_succ_of_le small))).eqTrans
        (Common.mul_one_right _)
    exact le_congr hsg1.eqSymm hvr.eqSymm (le_refl _)

/-- Upper divisibility: `Q_prime(A, B) ∣ (pri B)^{B ∸ A}` for `1 ≤ A`. -/
theorem general_prime_window_dvd_pri_pow (A B : PTm n) (ha : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] dvd (projectedProduct unitWeight primeOnlyProfile A B zero)
      (pw (pri B) (monus B A)) := by
  have hL_pos := projectedProduct_unitWeight_pos (Γ := Γ) primeOnlyProfile A B
  have hR_pos := pw_pos' (pri_pos (Γ := Γ) B) (monus B A)
  refine dvd_of_all_val_le hL_pos hR_pos (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  let As := Syn.shift A
  let Bs := Syn.shift B
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have has : Δ ⊢[PRAAx] le one As := by
    simpa only [As, Syn.shift, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      using (Order.shift_le ha).wk
  have hl_eq : Syn.shift (projectedProduct unitWeight primeOnlyProfile A B zero) =
      projectedProduct unitWeight primeOnlyProfile As Bs zero := by
    simp [As, Bs, Syn.shift, projectedProduct, unitWeight, subst_ap2, subst_pairT]
  have hr_eq : Syn.shift (pw (pri B) (monus B A)) = pw (pri Bs) (monus Bs As) := by
    simp [As, Bs, Syn.shift, pw]
  rw [hl_eq, hr_eq]
  have hvr : Δ ⊢[PRAAx] val (var 0) (pw (pri Bs) (monus Bs As)) ≐
      monus Bs As * sg (monus (succ Bs) (var 0)) :=
    (val_pow_eq hq (pri_pos Bs) (monus Bs As)).eqTrans
      (congrMul (.eqRefl _) (val_pri hq Bs))
  refine le_congr (.eqRefl _) hvr.eqSymm ?_
  ipra_cases (lt_or_le Bs (var 0)) as [big, small] with [hq, has]
  · exact le_congr (val_projectedProduct_unitWeight_gt primeOnlyProfile As Bs (var 0) hq big).eqSymm
      (.eqRefl _) (zero_le _)
  · have hvl := (val_projectedProduct_unitWeight_le primeOnlyProfile As Bs (var 0) hq small).eqTrans
      (prime_only_profile_at As Bs (var 0))
    have hsg1 : _ ⊢[PRAAx] monus Bs As * sg (monus (succ Bs) (var 0)) ≐ monus Bs As :=
      (congrMul (.eqRefl _) (Totatives.sg_lt (Order.lt_succ_of_le small))).eqTrans
        (Common.mul_one_right _)
    exact le_congr hvl.eqSymm hsg1.eqSymm (width_general_le As Bs (var 0) has)

/-- Lower divisibility in primorial-layer form: `(pri A)^{B ∸ A} ∣ primorialLayers A B`. -/
theorem pri_pow_dvd_primorialLayers (A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] dvd (pw (pri A) (monus B A)) (primorialLayers A B) :=
  dvd_congr (unweighted_prime_window_eq_primorial_layers A B ha hab)
    (pri_pow_dvd_general_prime_window A B ha hab)

/-- Upper divisibility in primorial-layer form: `primorialLayers A B ∣ (pri B)^{B ∸ A}`. -/
theorem primorialLayers_dvd_pri_pow (A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] dvd (primorialLayers A B) (pw (pri B) (monus B A)) :=
  dvd_congr_left (unweighted_prime_window_eq_primorial_layers A B ha hab)
    (general_prime_window_dvd_pri_pow A B ha)

/-- Order lower bound: `(pri A)^{B ∸ A} ≤ Q_prime(A, B)` for `1 ≤ A ≤ B`. -/
theorem pri_pow_le_general_prime_window (A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] le (pw (pri A) (monus B A))
      (projectedProduct unitWeight primeOnlyProfile A B zero) :=
  dvd_le_of_pos (pri_pow_dvd_general_prime_window A B ha hab)
    (projectedProduct_unitWeight_pos (Γ := Γ) primeOnlyProfile A B)

/-- Order upper bound: `Q_prime(A, B) ≤ (pri B)^{B ∸ A}` for `1 ≤ A`. -/
theorem general_prime_window_le_pri_pow (A B : PTm n) (ha : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (projectedProduct unitWeight primeOnlyProfile A B zero)
      (pw (pri B) (monus B A)) :=
  dvd_le_of_pos (general_prime_window_dvd_pri_pow A B ha) (pw_pos' (pri_pos B) (monus B A))

/-- Lower `blog` bound for arbitrary reciprocal windows:
`(B ∸ A) · blog (pri A) ≤ blog Q_prime(A, B)` for `1 ≤ A ≤ B`. -/
theorem blog_general_prime_window_lower (A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] le (monus B A * blog (pri A))
      (blog (projectedProduct unitWeight primeOnlyProfile A B zero)) :=
  le_trans (blog_mul_le_blog_pw (one_le_of_pos' (pri_pos A)))
    (blog_mono (pri_pow_le_general_prime_window A B ha hab))

/-- Upper `blog` bound for arbitrary reciprocal windows:
`blog Q_prime(A, B) ≤ (B ∸ A) · (blog (pri B) + 1)` for `1 ≤ A < B`. -/
theorem blog_general_prime_window_upper (A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hw : Γ ⊢[PRAAx] le one (monus B A)) :
    Γ ⊢[PRAAx] le (blog (projectedProduct unitWeight primeOnlyProfile A B zero))
      (monus B A * succ (blog (pri B))) :=
  le_trans (blog_mono (general_prime_window_le_pri_pow A B ha))
    (blog_pw_le_mul_succ_blog hw)

-- ============================================================================
-- Section 2: Short-window straddling brackets around X
-- ============================================================================

private theorem monus_sub_eq {X H : PTm n} (h : Γ ⊢[PRAAx] le H X) :
    Γ ⊢[PRAAx] monus X (monus X H) ≐ H := by
  have he : Γ ⊢[PRAAx] H + monus X H ≐ X := (eq_add_of_le h).eqSymm
  have hle : Γ ⊢[PRAAx] le (monus X H) X := le_congr (.eqRefl _) he (le_add_left _ H)
  have hsum : Γ ⊢[PRAAx] monus X (monus X H) + monus X H ≐ H + monus X H :=
    (add_comm _ _).eqTrans ((eq_add_of_le hle).eqSymm.eqTrans he.eqSymm)
  exact le_antisymm
    (le_of_add_le_add_right (c := monus X H) (le_congr (.eqRefl _) hsum (le_refl _)))
    (le_of_add_le_add_right (c := monus X H) (le_congr hsum (.eqRefl _) (le_refl _)))

private theorem monus_add_eq (X H : PTm n) :
    Γ ⊢[PRAAx] monus (X + H) X ≐ H := by
  have hsum : Γ ⊢[PRAAx] monus (X + H) X + X ≐ H + X :=
    (add_comm _ _).eqTrans ((eq_add_of_le (le_add_right X H)).eqSymm.eqTrans (add_comm X H))
  exact le_antisymm
    (le_of_add_le_add_right (c := X) (le_congr (.eqRefl _) hsum (le_refl _)))
    (le_of_add_le_add_right (c := X) (le_congr hsum (.eqRefl _) (le_refl _)))

/-- Left straddling bracket: for `1 ≤ H < X`,
`blog Q_prime(X ∸ H, X) ≤ H · (blog (pri X) + 1)`. -/
theorem short_window_blog_pri_lower (X H : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hHX : Γ ⊢[PRAAx] lt H X) :
    Γ ⊢[PRAAx] le (blog (projectedProduct unitWeight primeOnlyProfile (monus X H) X zero))
      (H * succ (blog (pri X))) := by
  have hsub1 : Γ ⊢[PRAAx] le one (monus X H) := Common.one_le_monus_of_lt H X hHX
  have hwid : Γ ⊢[PRAAx] monus X (monus X H) ≐ H := monus_sub_eq (le_of_lt hHX)
  have hw1 : Γ ⊢[PRAAx] le one (monus X (monus X H)) := le_congr (.eqRefl one) hwid.eqSymm hH
  exact le_congr (.eqRefl _) (congrMul hwid (.eqRefl _))
    (blog_general_prime_window_upper (monus X H) X hsub1 hw1)

/-- Right straddling bracket: for `1 ≤ X`,
`H · blog (pri X) ≤ blog Q_prime(X, X + H)`. -/
theorem short_window_blog_pri_upper (X H : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (H * blog (pri X))
      (blog (projectedProduct unitWeight primeOnlyProfile X (X + H) zero)) := by
  have hwid := monus_add_eq (Γ := Γ) X H
  exact le_congr (congrMul hwid (.eqRefl _)) (.eqRefl _)
    (blog_general_prime_window_lower X (X + H) hX (le_add_right X H))

-- ============================================================================
-- Section 3: Asymptotically exact short-window RiemannIPRA.RH endpoints
-- ============================================================================

/-- On `largeRootRange`, `rhRoot < rhCutoff`. -/
theorem rhRoot_lt_rhCutoff :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] lt rhRoot rhCutoff := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  have hr2 : Δ ⊢[PRAAx] le two rhRoot :=
    le_trans (by ipra_le 510998) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have hsr : Δ ⊢[PRAAx] le (succ rhRoot) (two * rhRoot) := by
    ipra_le sl hr2 + 1
  exact le_trans (le_trans hsr (mul_le_mul_right rhRoot hr2)) (isqrt_le rhCutoff)

/-- On `largeRootRange`, `2 * rhRoot < 2 * rhCutoff`. -/
theorem two_rhRoot_lt_two_rhCutoff :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] lt (num 2 * rhRoot) (num 2 * rhCutoff) := by
  have h := rhRoot_lt_rhCutoff
  exact le_trans (by ipra_le 1) (mul_le_mul_left (num 2) h)

/-- **Asymptotically exact short-window `RiemannIPRA.RH` endpoint**:
straddles `X = rhCutoff` and `2X = num 2 * rhCutoff` with short windows of width
`H = rhRoot` and `2H = num 2 * rhRoot`. Both sides of `hfwd` and `hbwd` have
the exact same leading asymptotic `4 H X / ln 2`. -/
theorem rh_of_short_reciprocal_window_bounds
    (P_fwd P_bwd : PTm 1)
    (hfwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (blog (projectedProduct unitWeight primeOnlyProfile
            (num 2 * rhCutoff) (num 2 * rhCutoff + num 2 * rhRoot) zero))
         (num 4 * blog (projectedProduct unitWeight primeOnlyProfile
            (monus rhCutoff rhRoot) rhCutoff zero) +
          num 2 * rhRoot * P_fwd))
    (hbwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (num 4 * blog (projectedProduct unitWeight primeOnlyProfile
            rhCutoff (rhCutoff + rhRoot) zero))
         (blog (projectedProduct unitWeight primeOnlyProfile
            (monus (num 2 * rhCutoff) (num 2 * rhRoot)) (num 2 * rhCutoff) zero) +
          num 2 * rhRoot * P_bwd))
    (hbud_fwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (P_fwd + num 2)
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))))
    (hbud_bwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (P_bwd + one)
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  have hH1 : Δ ⊢[PRAAx] le one rhRoot :=
    le_trans (by ipra_le 510999) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have h2H1 : Δ ⊢[PRAAx] le one (num 2 * rhRoot) := by ipra_le sl hH1 + 𝔞 rhRoot
  have h2Hpos := Common.pos_of_one_le h2H1
  have hX1 : Δ ⊢[PRAAx] le one rhCutoff := by ipra_le 𝔞 (var 0) + 99
  have h2X1 : Δ ⊢[PRAAx] le one (num 2 * rhCutoff) := by ipra_le sl hX1 + 𝔞 rhCutoff
  have hlt1 : Δ ⊢[PRAAx] lt rhRoot rhCutoff := rhRoot_lt_rhCutoff
  have hlt2 : Δ ⊢[PRAAx] lt (num 2 * rhRoot) (num 2 * rhCutoff) := two_rhRoot_lt_two_rhCutoff
  have hup_2X := short_window_blog_pri_upper (num 2 * rhCutoff) (num 2 * rhRoot) h2X1
  have hlo_X := short_window_blog_pri_lower rhCutoff rhRoot hH1 hlt1
  have hup_X := short_window_blog_pri_upper rhCutoff rhRoot hX1
  have hlo_2X := short_window_blog_pri_lower (num 2 * rhCutoff) (num 2 * rhRoot) h2H1 hlt2
  have hfwd_sc : Δ ⊢[PRAAx]
      le (num 2 * rhRoot * blog (pri (num 2 * rhCutoff)))
         (num 2 * rhRoot * ((blog (pri rhCutoff) + blog (pri rhCutoff)) + (P_fwd + num 2))) := by
    have ht := le_trans (le_trans hup_2X hfwd) (add_le_add_right (num 2 * rhRoot * P_fwd)
      (mul_le_mul_left (num 4) hlo_X))
    have hsucc : Δ ⊢[PRAAx] succ (blog (pri rhCutoff)) ≐ blog (pri rhCutoff) + one :=
      succ_eq_add_one _
    exact le_congr (.eqRefl _)
      ((congrAdd (congrMul (.eqRefl (num 4)) (congrMul (.eqRefl rhRoot) hsucc))
          (.eqRefl (num 2 * rhRoot * P_fwd))).eqTrans
        (by ipra_ring)) ht
  have hfwd_final : Δ ⊢[PRAAx]
      le (blog (pri (num 2 * rhCutoff)))
         ((blog (pri rhCutoff) + blog (pri rhCutoff)) +
          rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
            (num 1 + blog (num 2 * rhCutoff))))) :=
    le_trans (Common.mul_cancel_le h2H1 hfwd_sc) (add_le_add_left _ hbud_fwd)
  have hbwd_sc : Δ ⊢[PRAAx]
      le (num 2 * rhRoot * (blog (pri rhCutoff) + blog (pri rhCutoff)))
         (num 2 * rhRoot * (blog (pri (num 2 * rhCutoff)) + (P_bwd + one))) := by
    have h4up : Δ ⊢[PRAAx] le (num 2 * rhRoot * (blog (pri rhCutoff) + blog (pri rhCutoff)))
        (num 4 * blog (projectedProduct unitWeight primeOnlyProfile rhCutoff (rhCutoff + rhRoot) zero)) :=
      le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) hup_X)
    have ht := le_trans (le_trans h4up hbwd) (add_le_add_right (num 2 * rhRoot * P_bwd) hlo_2X)
    have hsucc : Δ ⊢[PRAAx] succ (blog (pri (num 2 * rhCutoff))) ≐
        blog (pri (num 2 * rhCutoff)) + one := succ_eq_add_one _
    exact le_congr (.eqRefl _)
      ((congrAdd (congrMul (.eqRefl (num 2 * rhRoot)) hsucc)
          (.eqRefl (num 2 * rhRoot * P_bwd))).eqTrans
        (by ipra_ring)) ht
  have hbwd_final : Δ ⊢[PRAAx]
      le (blog (pri rhCutoff) + blog (pri rhCutoff))
         (blog (pri (num 2 * rhCutoff)) +
          rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
            (num 1 + blog (num 2 * rhCutoff))))) :=
    le_trans (Common.mul_cancel_le h2H1 hbwd_sc) (add_le_add_left _ hbud_bwd)
  exact rh_of_large_primorial_blog_bounds (absd_le hfwd_final hbwd_final)

/-- Shorthand for the combined non-prime residual `blog L + blog H + blog E` of window `(A, B)`. -/
abbrev windowRest (A B : PTm n) : PTm n :=
  blog (lcmLayersProduct (A * B) A) +
    blog (projectedProduct unitWeight higherOnlyProfile A B zero) +
    blog (excessTail A B)

/-- **Asymptotically exact 4-short-window exact-factorial `RiemannIPRA.RH` endpoint**:
expresses `hfwd` and `hbwd` directly in terms of `blog((A·B)!)` minus `windowRest A B`
on the four short windows straddling `X = rhCutoff` and `2X = num 2 * rhCutoff`. -/
theorem rh_of_short_window_exact_factorial_bounds
    (P_fwd P_bwd : PTm 1)
    (hfwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (blog (fact (num 2 * rhCutoff * (num 2 * rhCutoff + num 2 * rhRoot))) +
          num 4 * windowRest (monus rhCutoff rhRoot) rhCutoff)
         (num 4 * blog (fact (monus rhCutoff rhRoot * rhCutoff)) +
          windowRest (num 2 * rhCutoff) (num 2 * rhCutoff + num 2 * rhRoot) +
          num 2 * rhRoot * P_fwd))
    (hbwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (num 4 * blog (fact (rhCutoff * (rhCutoff + rhRoot))) +
          windowRest (monus (num 2 * rhCutoff) (num 2 * rhRoot)) (num 2 * rhCutoff))
         (blog (fact (monus (num 2 * rhCutoff) (num 2 * rhRoot) * (num 2 * rhCutoff))) +
          num 4 * windowRest rhCutoff (rhCutoff + rhRoot) +
          num 2 * rhRoot * P_bwd))
    (hbud_fwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le ((P_fwd + one) + num 2)
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))))
    (hbud_bwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le ((P_bwd + one) + one)
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  let X : PTm 1 := rhCutoff
  let H : PTm 1 := rhRoot
  let Y : PTm 1 := num 2 * rhCutoff
  let K : PTm 1 := num 2 * rhRoot
  have hX1 : Δ ⊢[PRAAx] le one rhCutoff := by ipra_le 𝔞 (var 0) + 99
  have hY1 : Δ ⊢[PRAAx] le one (num 2 * rhCutoff) := by ipra_le sl hX1 + 𝔞 rhCutoff
  have hH1 : Δ ⊢[PRAAx] le one rhRoot :=
    le_trans (by ipra_le 510999) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have h12_le : Δ ⊢[PRAAx] le (num 12) (num 2 * rhRoot * one) := by
    have h6 : Δ ⊢[PRAAx] le (num 6) rhRoot :=
      le_trans (by ipra_le 510994) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
    ipra_le 2 * sl h6
  have h3_le : Δ ⊢[PRAAx] le (num 3) (num 2 * rhRoot * one) := le_trans (by ipra_le 9) h12_le
  have hXM_1 : Δ ⊢[PRAAx] le one (monus X H) := Common.one_le_monus_of_lt H X rhRoot_lt_rhCutoff
  have hYM_1 : Δ ⊢[PRAAx] le one (monus Y K) :=
    Common.one_le_monus_of_lt K Y two_rhRoot_lt_two_rhCutoff
  have hwin_lo (A B : PTm 1) (ha : Δ ⊢[PRAAx] le one A) (hab : Δ ⊢[PRAAx] le A B) :
      Δ ⊢[PRAAx] le (blog (projectedProduct unitWeight primeOnlyProfile A B zero) + windowRest A B)
        (blog (fact (A * B))) := by
    have hs := (blog_fact_dyadic_sandwich (Γ := Δ) A B ha hab).andE₁
    have hp : Δ ⊢[PRAAx] blog (projectedProduct unitWeight primeOnlyProfile A B zero) ≐
        blog (primorialLayers A B) :=
      congrAp1 logCode (unweighted_prime_window_eq_primorial_layers A B ha hab)
    exact le_congr ((congrAdd hp (.eqRefl _)).eqTrans (by dsimp only [windowRest]; ipra_ring)).eqSymm
      (.eqRefl _) hs
  have hwin_hi (A B : PTm 1) (ha : Δ ⊢[PRAAx] le one A) (hab : Δ ⊢[PRAAx] le A B) :
      Δ ⊢[PRAAx] le (blog (fact (A * B)))
        (blog (projectedProduct unitWeight primeOnlyProfile A B zero) + windowRest A B + num 3) := by
    have hs := (blog_fact_dyadic_sandwich (Γ := Δ) A B ha hab).andE₂
    have hp : Δ ⊢[PRAAx] blog (projectedProduct unitWeight primeOnlyProfile A B zero) ≐
        blog (primorialLayers A B) :=
      congrAp1 logCode (unweighted_prime_window_eq_primorial_layers A B ha hab)
    exact le_trans hs
      (le_congr (.eqRefl _)
        ((congrAdd (congrAdd hp (.eqRefl _)) (.eqRefl _)).eqTrans
          (by dsimp only [windowRest]; ipra_ring)).eqSymm (le_refl _))
  have h1_lo := hwin_lo Y (Y + K) hY1 (le_add_right Y K)
  have h2_hi := hwin_hi (monus X H) X hXM_1 (Common.monus_le_self X H)
  have h3_lo := hwin_lo X (X + H) hX1 (le_add_right X H)
  have h4_hi := hwin_hi (monus Y K) Y hYM_1 (Common.monus_le_self Y K)
  have hfwd' : Δ ⊢[PRAAx]
      le (blog (projectedProduct unitWeight primeOnlyProfile Y (Y + K) zero))
         (num 4 * blog (projectedProduct unitWeight primeOnlyProfile (monus X H) X zero) +
          K * (P_fwd + one)) := by
    have s1 := le_trans (add_le_add_right (num 4 * windowRest (monus X H) X) h1_lo) hfwd
    have s2 := le_trans (le_congr (.eqRefl _) (by dsimp only [X, H, Y, K]; ipra_ring) s1)
      (add_le_add_right (windowRest Y (Y + K) + K * P_fwd) (mul_le_mul_left (num 4) h2_hi))
    have s3 := le_trans (le_congr (.eqRefl _) (by dsimp only [X, H, Y, K]; ipra_ring) s2)
      (add_le_add_left
        (num 4 * blog (projectedProduct unitWeight primeOnlyProfile (monus X H) X zero) +
          (num 4 * windowRest (monus X H) X + windowRest Y (Y + K)) + K * P_fwd) h12_le)
    refine le_of_add_le_add_right (c := num 4 * windowRest (monus X H) X + windowRest Y (Y + K)) ?_
    exact le_congr (by dsimp only [X, H, Y, K]; ipra_ring)
      (by dsimp only [X, H, Y, K]; ipra_ring) s3
  have hbwd' : Δ ⊢[PRAAx]
      le (num 4 * blog (projectedProduct unitWeight primeOnlyProfile X (X + H) zero))
         (blog (projectedProduct unitWeight primeOnlyProfile (monus Y K) Y zero) +
          K * (P_bwd + one)) := by
    have s1 := le_trans (add_le_add_right (windowRest (monus Y K) Y)
      (mul_le_mul_left (num 4) h3_lo)) hbwd
    have s2 := le_trans (le_congr (.eqRefl _) (by dsimp only [X, H, Y, K]; ipra_ring) s1)
      (add_le_add_right (num 4 * windowRest X (X + H) + K * P_bwd) h4_hi)
    have s3 := le_trans (le_congr (.eqRefl _) (by dsimp only [X, H, Y, K]; ipra_ring) s2)
      (add_le_add_left
        (blog (projectedProduct unitWeight primeOnlyProfile (monus Y K) Y zero) +
          (num 4 * windowRest X (X + H) + windowRest (monus Y K) Y) + K * P_bwd) h3_le)
    refine le_of_add_le_add_right (c := num 4 * windowRest X (X + H) + windowRest (monus Y K) Y) ?_
    exact le_congr (by dsimp only [X, H, Y, K]; ipra_ring)
      (by dsimp only [X, H, Y, K]; ipra_ring) s3
  exact rh_of_short_reciprocal_window_bounds (P_fwd + one) (P_bwd + one)
    hfwd' hbwd' hbud_fwd hbud_bwd

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ShortWindowPrimorialStraddlingAndExactRH
