import IPRADerivations.AnalyticNumberTheory.Riemann.DyadicWindowPrimorialAndBandEquivalenceRH
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowProjection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowProduct

/-!
# Unweighted Reciprocal-Window Primorial Layers and `RiemannIPRA.RH` Endpoints

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/`
(zero `GRH/` file imports), bridging the `ReciprocalWindow` Legendre/layer
machinery (`GRH-CLAIMS.md` lines 18358–18443) in the unweighted ordinary-RH
setting (`w ≡ 1`) directly to `pri`, `windowPri`, and `RiemannIPRA.RH`:

1. **Unweighted Reciprocal-Window Prime Products (`w ≡ 1`)**:
   - `unitWeight`, `inst2_unitWeight`, `primeOnlyProfile`, `higherOnlyProfile`,
     `prime_only_profile_at`, `higher_only_profile_at`.
   - `unweighted_projected_factorial`: specialization of `ReciprocalWindow.projected_factorial`.
   - `unweighted_window_eq_prime_mul_higher`: exact factorization
     `Q_full(X, Y) = Q_prime(X, Y) * Q_higher(X, Y)`.
   - `unweighted_prime_window_dvd_full_window` & `unweighted_prime_window_le_full_window`.
   - `unweighted_higher_cost_le`: `Q_higher(X, Y) ≤ Y^{2 m Y}` for `1 ≤ X ≤ Y`, `X ≤ m²`.
   - `unweighted_window_le_prime_mul_higher_cost`:
     `Q_full(X, Y) ≤ Q_prime(X, Y) * Y^{2 m Y}`.

2. **Dyadic Window (`Y = 2 X`) Multiplicities & Primorial Sandwich**:
   - `width_dyadic_low`: `width X (2 X) j = X` for `j ≤ X`, `X ≥ 1`.
   - `width_dyadic_le`: `width X (2 X) j ≤ X` for all `j`, `X ≥ 1`.
   - `pri_eq_shifted_prod`: `pri N = ∏_{i < N} (i + 1)^{isP (i + 1)}`.
   - `pri_pow_eq_prefix_dyadic_window`: `(pri X)^X = ∏_{i < X} row_i` on `Y = 2 X`.
   - `pri_pow_dvd_dyadic_prime_window` & `pri_pow_le_dyadic_prime_window`:
     `(pri X)^X ∣ Q_prime(X, 2 X)` and `(pri X)^X ≤ Q_prime(X, 2 X)`.
   - `dyadic_prime_window_le_pri_two_mul_pow`: `Q_prime(X, 2 X) ≤ (pri (2 X))^X`.
   - `blog_mul_le_blog_pw`, `blog_pw_le_mul_succ_blog`:
     `E · blog A ≤ blog (A^E)` (for `A ≥ 1`) and `blog (A^E) ≤ E · (blog A + 1)`.
   - `blog_pri_mul_le_blog_dyadic_window` & `blog_dyadic_window_le_mul_blog_pri_succ`:
     `X · blog (pri X) ≤ blog Q_prime(X, 2 X) ≤ X · (blog (pri (2 X)) + 1)`.

3. **Reciprocal-Window `RiemannIPRA.RH` Endpoint**:
   - `rh_of_unweighted_dyadic_window_sandwich`: reduces `([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH`
     on `largeRootRange` to dyadic bounds comparing `blog Q_prime(rhCutoff, 2 rhCutoff)` against
     `rhCutoff · blog (pri rhCutoff)` and `rhCutoff · blog (pri (2 rhCutoff))`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ReciprocalWindowPrimorialLayersRH

open_ipra exports
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NaturalDistance (absd absd_le)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (f_zero subst_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimorialUpper (pri pri_pos pri_zero pri_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
  (width higher higher_power_le product_le
   projectedRow projectedProduct projected_row_at projected_positive projected_factorial
   factorialProfile windowProfile correctionProfile
   window_profile_at subst_width subst_higher)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
  (blog pw_blog_le lt_blog_all le_blog_of_pw_le le_one_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH
  (rhCutoff rhRoot largeRootRange)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PrimorialPrimePowerDefectAndThetaRH
  (blog_le_of_lt_pw_succ rh_of_large_primorial_blog_bounds)
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT maxT_eq_left le_maxT_l)

variable {k : ℕ} {Γ : List (Fm PTm k)}

-- ============================================================================
-- Section 1: Unweighted reciprocal-window prime products (w ≡ 1)
-- ============================================================================

/-- Constant weight `1` across all prime bases. -/
def unitWeight : PTm 2 := one

theorem inst2_unitWeight (i z : PTm k) : inst2 unitWeight i z = one := by
  simp [inst2, unitWeight]

/-- Exponent profile keeping only the first prime power `p^1` (`width X Y p`). -/
def primeOnlyProfile : PTm 2 :=
  width (fstT (var 1)) (sndT (var 1)) (var 0)

/-- Exponent profile keeping only higher prime powers `p^{≥ 2}` (`higher X Y p Y`). -/
def higherOnlyProfile : PTm 2 :=
  higher (fstT (var 1)) (sndT (var 1)) (var 0) (sndT (var 1))

theorem prime_only_profile_at (X Y p : PTm k) :
    Γ ⊢[PRAAx] inst2 primeOnlyProfile p (pairT X Y) ≐ width X Y p := by
  ipra_eval [primeOnlyProfile, subst_width]

theorem higher_only_profile_at (X Y p : PTm k) :
    Γ ⊢[PRAAx] inst2 higherOnlyProfile p (pairT X Y) ≐ higher X Y p Y := by
  ipra_eval [higherOnlyProfile, subst_higher]

/-- Specialization of `ReciprocalWindow.projected_factorial` to unit weights. -/
theorem unweighted_projected_factorial (X Y : PTm k)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] projectedProduct unitWeight factorialProfile X Y zero ≐
      projectedProduct unitWeight windowProfile X Y zero *
        projectedProduct unitWeight correctionProfile X Y zero :=
  projected_factorial unitWeight X Y zero hx hxy

/-- Exact split of the unweighted window product into prime (`p^1`) and higher-power (`p^{≥2}`) factors. -/
theorem unweighted_window_eq_prime_mul_higher (X Y : PTm k) :
    Γ ⊢[PRAAx] projectedProduct unitWeight windowProfile X Y zero ≐
      projectedProduct unitWeight primeOnlyProfile X Y zero *
        projectedProduct unitWeight higherOnlyProfile X Y zero := by
  unfold projectedProduct
  refine prod_mul_of ?_
  ipra_enter [_hi] using [subst_pairT]
  ipra_scope i _ Δ shifting [X, Y]
  let p := succ i
  let t := pairT X' Y'
  have h1 := projected_row_at (Γ := Δ) unitWeight windowProfile i zero t
  have h2 := projected_row_at (Γ := Δ) unitWeight primeOnlyProfile i zero t
  have h3 := projected_row_at (Γ := Δ) unitWeight higherOnlyProfile i zero t
  refine h1.eqTrans (.eqTrans ?_ (congrMul h2.eqSymm h3.eqSymm))
  rw [inst2_unitWeight]
  ipra_cases (isP_01 p) as [off, on]
  · exact (f_zero off).eqTrans ((congrMul (f_zero off) (f_zero off)).eqTrans (one_mul _)).eqSymm
  · have hsum : ((isP p ≐ one) :: Δ) ⊢[PRAAx] inst2 windowProfile p t ≐
        inst2 primeOnlyProfile p t + inst2 higherOnlyProfile p t :=
      (window_profile_at X' Y' p).eqTrans
        (congrAdd (prime_only_profile_at X' Y' p).eqSymm (higher_only_profile_at X' Y' p).eqSymm)
    refine .eqTrans ?_ (pw_add p _ _)
    refine congrAp2 powF ?_ (.eqRefl p)
    have hmul : ((isP p ≐ one) :: Δ) ⊢[PRAAx]
        isP p * (one * inst2 windowProfile p t) ≐
          isP p * (one * inst2 primeOnlyProfile p t) + isP p * (one * inst2 higherOnlyProfile p t) :=
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) hsum)).eqTrans (by ipra_ring)
    exact hmul

/-- `Q_prime(X, Y) ∣ Q_full(X, Y)`. -/
theorem unweighted_prime_window_dvd_full_window (X Y : PTm k) :
    Γ ⊢[PRAAx] dvd (projectedProduct unitWeight primeOnlyProfile X Y zero)
                   (projectedProduct unitWeight windowProfile X Y zero) := by
  let a := projectedProduct unitWeight primeOnlyProfile X Y zero
  have hpos : Γ ⊢[PRAAx] a ≐ succ (pred a) :=
    Common.pos_of_one_le (projected_positive unitWeight primeOnlyProfile X Y zero)
  have hself : Γ ⊢[PRAAx] dvd a a :=
    dvd_congr_left hpos.eqSymm (dvd_congr hpos.eqSymm (dvd_self (pred a)))
  exact dvd_congr (unweighted_window_eq_prime_mul_higher (Γ := Γ) X Y).eqSymm
    (dvd_mul_all _ hself)

/-- `Q_prime(X, Y) ≤ Q_full(X, Y)`. -/
theorem unweighted_prime_window_le_full_window (X Y : PTm k) :
    Γ ⊢[PRAAx] le (projectedProduct unitWeight primeOnlyProfile X Y zero)
                  (projectedProduct unitWeight windowProfile X Y zero) :=
  le_congr (.eqRefl _) (unweighted_window_eq_prime_mul_higher X Y).eqSymm
    (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left _ (projected_positive unitWeight higherOnlyProfile X Y zero)))

/-- Higher-power window cost bound: for `1 ≤ X ≤ Y` and `X ≤ m²`, `Q_higher(X, Y) ≤ Y^{2 m Y}`. -/
theorem unweighted_higher_cost_le (X Y m : PTm k)
    (hx : Γ ⊢[PRAAx] le one X) (hy : Γ ⊢[PRAAx] le one Y)
    (rank : Γ ⊢[PRAAx] le X (m * m)) :
    Γ ⊢[PRAAx] le (projectedProduct unitWeight higherOnlyProfile X Y zero)
                  (pw Y (two * (m * Y))) := by
  have h := product_le (projectedRow unitWeight higherOnlyProfile)
    (pairT zero (pairT X Y)) X Y m one Y hx hy rank ?_
  · refine le_congr (.eqRefl _) ?_ h
    exact congrAp2 powF (one_mul _) (.eqRefl Y)
  · ipra_enter [_hi] with [hx, hy] using [subst_pairT, one, pw, subst_width]
    ipra_scope i _ Δ shifting [X, Y]
    let p := succ i
    have hrow := projected_row_at (Γ := Δ) unitWeight higherOnlyProfile i zero (pairT X' Y')
    have hprof := higher_only_profile_at (Γ := Δ) X' Y' p
    rw [inst2_unitWeight] at hrow
    refine le_congr hrow.eqSymm (congrAp2 powF (.eqRefl _) (pw_one Y').eqSymm) ?_
    ipra_cases (isP_01 p) as [off, on] with [hx, hy]
    · exact le_congr (f_zero off).eqSymm (.eqRefl _) (pw_one_le hy _)
    · have hexp : _ ⊢[PRAAx] isP p * (one * inst2 higherOnlyProfile p (pairT X' Y')) ≐
          higher X' Y' p Y' :=
        (congrMul on ((one_mul _).eqTrans hprof.wk)).eqTrans (one_mul _)
      exact le_congr (congrAp2 powF hexp.eqSymm (.eqRefl p)) (.eqRefl _)
        (higher_power_le X' Y' p Y' hx hy (Common.one_le_succ i))

/-- `Q_full(X, Y) ≤ Q_prime(X, Y) · Y^{2 m Y}` for `1 ≤ X ≤ Y` and `X ≤ m²`. -/
theorem unweighted_window_le_prime_mul_higher_cost (X Y m : PTm k)
    (hx : Γ ⊢[PRAAx] le one X) (hy : Γ ⊢[PRAAx] le one Y)
    (rank : Γ ⊢[PRAAx] le X (m * m)) :
    Γ ⊢[PRAAx] le (projectedProduct unitWeight windowProfile X Y zero)
                  (projectedProduct unitWeight primeOnlyProfile X Y zero *
                    pw Y (two * (m * Y))) :=
  le_congr (unweighted_window_eq_prime_mul_higher X Y).eqSymm (.eqRefl _)
    (mul_le_mul_left _ (unweighted_higher_cost_le X Y m hx hy rank))

-- ============================================================================
-- Section 2: Dyadic window (Y = 2 X) multiplicities and primorial sandwich
-- ============================================================================

/-- On `Y = 2 X`, every `j ≤ X` with `X ≥ 1` has exact multiplicity `width X (2 X) j = X`. -/
theorem width_dyadic_low {X j : PTm k}
    (hx : Γ ⊢[PRAAx] le one X) (hj : Γ ⊢[PRAAx] le j X) :
    Γ ⊢[PRAAx] width X (num 2 * X) j ≐ X := by
  unfold width
  have hmax : Γ ⊢[PRAAx] maxT X j ≐ X := maxT_eq_left hj
  have hdiv : Γ ⊢[PRAAx] quo (X * (num 2 * X)) X ≐ num 2 * X :=
    Division.quo_eq_mul (Common.pos_of_one_le hx) (.eqRefl _)
  have hq : Γ ⊢[PRAAx] quo (X * (num 2 * X)) (maxT X j) ≐ num 2 * X :=
    (congrAp2 quoF (.eqRefl _) hmax).eqTrans hdiv
  have heq : Γ ⊢[PRAAx] num 2 * X ≐ X + X := by ipra_ring
  have hsub : Γ ⊢[PRAAx] monus (X + X) X ≐ X :=
    add_left_cancel ((eq_add_of_le (le_add_right X X)).eqSymm)
  exact (congrMonus (hq.eqTrans heq) (.eqRefl X)).eqTrans hsub

/-- On `Y = 2 X`, every `j` with `X ≥ 1` has multiplicity `width X (2 X) j ≤ X`. -/
theorem width_dyadic_le {X j : PTm k} (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (width X (num 2 * X) j) X := by
  unfold width
  have hpos := Common.pos_of_one_le (le_trans hx (le_maxT_l X j))
  have hpaid := Division.mul_quo_le (x := X * (num 2 * X)) hpos
  have hq : Γ ⊢[PRAAx] le (quo (X * (num 2 * X)) (maxT X j)) (num 2 * X) :=
    Common.mul_cancel_le hx (le_trans (mul_le_mul_right _ (le_maxT_l X j)) hpaid)
  exact Order.monus_le_of_le_add
    (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 2 * X ≐ X + X) hq)

/-- Shifted-index body `(i + 1)^{isP (i + 1)}` for `pri`. -/
def shiftedPriBody : PTm 2 :=
  pw (succ (var 0)) (isP (succ (var 0)) * one)

theorem inst2_shiftedPriBody (i z : PTm k) :
    inst2 shiftedPriBody i z = pw (succ i) (isP (succ i) * one) := by
  simp [inst2, shiftedPriBody, pw]

/-- `pri N = ∏_{i < N} (i + 1)^{isP (i + 1)}` for every `N`. -/
theorem pri_eq_shifted_prod (N : PTm k) :
    Γ ⊢[PRAAx] pri N ≐ ap2 (prodF shiftedPriBody) N zero := by
  let P : Fm PTm (k + 1) :=
    pri (var 0) ≐ ap2 (prodF shiftedPriBody) (var 0) zero
  have h := qfIndUpTo (Γ := Γ) (P := P) N trivial
    (by
      have h0 : P.subst (Syn.inst zero) = (pri zero ≐ ap2 (prodF shiftedPriBody) zero zero) := by
        simp [P]
      rw [h0]
      exact pri_zero.eqTrans (prod_zero shiftedPriBody zero).eqSymm)
    (by
      refine .impI ?_
      have hsr : P.subst (Syn.repl (succ (var 0))) =
          (pri (succ (var 0)) ≐ ap2 (prodF shiftedPriBody) (succ (var 0)) zero) := by
        simp [P]
      rw [hsr]
      have hih : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
          pri (var 0) ≐ ap2 (prodF shiftedPriBody) (var 0) zero := Prf.hyp1
      exact (pri_succ (var 0)).eqTrans
        ((congrMul hih (by rw [inst2_shiftedPriBody]; exact .eqRefl _)).eqTrans
          (prod_succ' shiftedPriBody (var 0) zero).eqSymm))
  have hN : P.subst (Syn.inst N) = (pri N ≐ ap2 (prodF shiftedPriBody) N zero) := by
    simp [P]
  rwa [hN] at h

/-- Exact prefix identity: on `Y = 2 X` with `X ≥ 1`,
`(pri X)^X = ∏_{i < X} projectedRow unitWeight primeOnlyProfile i (0, (X, 2 X))`. -/
theorem pri_pow_eq_prefix_dyadic_window (X : PTm k) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] pw (pri X) X ≐
      ap2 (prodF (projectedRow unitWeight primeOnlyProfile)) X
          (pairT zero (pairT X (num 2 * X))) := by
  let z : PTm k := pairT zero (pairT X (num 2 * X))
  let P : Fm PTm (k + 1) :=
    pw (pri (var 0)) (Syn.shift X) ≐
      ap2 (prodF (projectedRow unitWeight primeOnlyProfile)) (var 0) (Syn.shift z)
  have h := qfIndUpTo (Γ := Γ) (P := P) X trivial
    (by
      have h0 : P.subst (Syn.inst zero) =
          (pw (pri zero) X ≐ ap2 (prodF (projectedRow unitWeight primeOnlyProfile)) zero z) := by
        simp [P, Syn.subst_inst_shift]
      rw [h0]
      exact (congrAp2 powF (.eqRefl X) pri_zero).eqTrans
        ((pw_base_one X).eqTrans (prod_zero _ z).eqSymm))
    (by
      refine .impI ?_
      let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift X) :: P :: Γ.map Fm.shift
      have hsr : P.subst (Syn.repl (succ (var 0))) =
          (pw (pri (succ (var 0))) (Syn.shift X) ≐
            ap2 (prodF (projectedRow unitWeight primeOnlyProfile)) (succ (var 0)) (Syn.shift z)) := by
        simp [P, subst_repl_shift]
      rw [hsr]
      have hih : Δ ⊢[PRAAx]
          pw (pri (var 0)) (Syn.shift X) ≐
            ap2 (prodF (projectedRow unitWeight primeOnlyProfile)) (var 0) (Syn.shift z) :=
        Prf.hyp1
      have hXs : Δ ⊢[PRAAx] le one (Syn.shift X) :=
        ((Order.shift_one_le hx).wk : (P :: Γ.map Fm.shift) ⊢[PRAAx] _).wk
      have hle : Δ ⊢[PRAAx] le (succ (var 0)) (Syn.shift X) := Prf.hyp0
      have hw : Δ ⊢[PRAAx] width (Syn.shift X) (num 2 * Syn.shift X) (succ (var 0)) ≐ Syn.shift X :=
        width_dyadic_low hXs hle
      have hzs : Syn.shift z = pairT zero (pairT (Syn.shift X) (num 2 * Syn.shift X)) := by
        simp [z, Syn.shift]
      have hrow : Δ ⊢[PRAAx]
          inst2 (projectedRow unitWeight primeOnlyProfile) (var 0) (Syn.shift z) ≐
            pw (succ (var 0)) (isP (succ (var 0)) * Syn.shift X) := by
        rw [hzs]
        refine (projected_row_at unitWeight primeOnlyProfile (var 0) zero
          (pairT (Syn.shift X) (num 2 * Syn.shift X))).eqTrans ?_
        rw [inst2_unitWeight]
        exact congrAp2 powF
          (congrMul (.eqRefl _)
            ((one_mul _).eqTrans ((prime_only_profile_at _ _ _).eqTrans hw)))
          (.eqRefl _)
      have hfac : Δ ⊢[PRAAx]
          pw (pw (succ (var 0)) (isP (succ (var 0)) * one)) (Syn.shift X) ≐
            pw (succ (var 0)) (isP (succ (var 0)) * Syn.shift X) :=
        (pw_pow _ _ _).eqTrans
          (congrAp2 powF (congrMul (Common.mul_one_right _) (.eqRefl _)) (.eqRefl _))
      have hstep_lhs : Δ ⊢[PRAAx]
          pw (pri (succ (var 0))) (Syn.shift X) ≐
            pw (pri (var 0)) (Syn.shift X) *
              pw (succ (var 0)) (isP (succ (var 0)) * Syn.shift X) :=
        (congrAp2 powF (.eqRefl _) (pri_succ (var 0))).eqTrans
          ((pw_mul_bases _ _ _).eqTrans (congrMul (.eqRefl _) hfac))
      exact hstep_lhs.eqTrans
        ((congrMul hih hrow.eqSymm).eqTrans (prod_succ' _ (var 0) (Syn.shift z)).eqSymm))
  have hX : P.subst (Syn.inst X) =
      (pw (pri X) X ≐ ap2 (prodF (projectedRow unitWeight primeOnlyProfile)) X z) := by
    simp [P, Syn.subst_inst_shift]
  rwa [hX] at h

/-- `(pri X)^X ∣ Q_prime(X, 2 X)` for `X ≥ 1`. -/
theorem pri_pow_dvd_dyadic_prime_window (X : PTm k) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] dvd (pw (pri X) X)
                   (projectedProduct unitWeight primeOnlyProfile X (num 2 * X) zero) := by
  let z : PTm k := pairT zero (pairT X (num 2 * X))
  have h2X : Γ ⊢[PRAAx] num 2 * X ≐ X + X := by ipra_ring
  have hsplit := prod_split_of_eq (projectedRow unitWeight primeOnlyProfile) (x := z) h2X
  have hpre := pri_pow_eq_prefix_dyadic_window X hx
  have hd : Γ ⊢[PRAAx] dvd (pw (pri X) X) (pw (pri X) X) := dvd_refl _
  exact dvd_congr hsplit.eqSymm
    (dvd_mul_all (ap2 (prodF (offB (projectedRow unitWeight primeOnlyProfile))) X (pairT X z))
      (dvd_congr hpre hd))

/-- `(pri X)^X ≤ Q_prime(X, 2 X)` for `X ≥ 1`. -/
theorem pri_pow_le_dyadic_prime_window (X : PTm k) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (pw (pri X) X)
                  (projectedProduct unitWeight primeOnlyProfile X (num 2 * X) zero) :=
  dvd_le' (pw_pos' (pri_pos X) X)
    (pri_pow_dvd_dyadic_prime_window X hx)
    (Common.pos_of_one_le (projected_positive unitWeight primeOnlyProfile X (num 2 * X) zero))

/-- `Q_prime(X, 2 X) ≤ (pri (2 X))^X` for `X ≥ 1`. -/
theorem dyadic_prime_window_le_pri_two_mul_pow (X : PTm k) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (projectedProduct unitWeight primeOnlyProfile X (num 2 * X) zero)
                  (pw (pri (num 2 * X)) X) := by
  let z : PTm k := pairT zero (pairT X (num 2 * X))
  let P : Fm PTm (k + 1) :=
    le (ap2 (prodF (projectedRow unitWeight primeOnlyProfile)) (var 0) (Syn.shift z))
       (pw (pri (var 0)) (Syn.shift X))
  have h := qfIndUpTo (Γ := Γ) (P := P) (num 2 * X) (le_QF _ _)
    (by
      have h0 : P.subst (Syn.inst zero) =
          le (ap2 (prodF (projectedRow unitWeight primeOnlyProfile)) zero z) (pw (pri zero) X) := by
        simp [P, Syn.subst_inst_shift]
      rw [h0]
      exact le_congr (prod_zero _ z).eqSymm
        ((congrAp2 powF (.eqRefl X) pri_zero).eqTrans (pw_base_one X)).eqSymm (le_refl one))
    (by
      refine .impI ?_
      let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift (num 2 * X)) :: P :: Γ.map Fm.shift
      have hsr : P.subst (Syn.repl (succ (var 0))) =
          le (ap2 (prodF (projectedRow unitWeight primeOnlyProfile)) (succ (var 0)) (Syn.shift z))
             (pw (pri (succ (var 0))) (Syn.shift X)) := by
        simp [P, subst_repl_shift]
      rw [hsr]
      have hih : Δ ⊢[PRAAx]
          le (ap2 (prodF (projectedRow unitWeight primeOnlyProfile)) (var 0) (Syn.shift z))
             (pw (pri (var 0)) (Syn.shift X)) := Prf.hyp1
      have hXs : Δ ⊢[PRAAx] le one (Syn.shift X) :=
        ((Order.shift_one_le hx).wk : (P :: Γ.map Fm.shift) ⊢[PRAAx] _).wk
      have hzs : Syn.shift z = pairT zero (pairT (Syn.shift X) (num 2 * Syn.shift X)) := by
        simp [z, Syn.shift]
      have hrow_le : Δ ⊢[PRAAx]
          le (inst2 (projectedRow unitWeight primeOnlyProfile) (var 0) (Syn.shift z))
             (pw (succ (var 0)) (isP (succ (var 0)) * Syn.shift X)) := by
        rw [hzs]
        have hrow := projected_row_at (Γ := Δ) unitWeight primeOnlyProfile (var 0) zero
          (pairT (Syn.shift X) (num 2 * Syn.shift X))
        rw [inst2_unitWeight] at hrow
        refine le_congr hrow.eqSymm (.eqRefl _) ?_
        exact pw_le_pw_exp (Common.one_le_succ _)
          (mul_le_mul_left _
            (le_congr ((one_mul _).eqTrans (prime_only_profile_at _ _ _)).eqSymm (.eqRefl _)
              (width_dyadic_le hXs)))
      have hfac : Δ ⊢[PRAAx]
          pw (pw (succ (var 0)) (isP (succ (var 0)) * one)) (Syn.shift X) ≐
            pw (succ (var 0)) (isP (succ (var 0)) * Syn.shift X) :=
        (pw_pow _ _ _).eqTrans
          (congrAp2 powF (congrMul (Common.mul_one_right _) (.eqRefl _)) (.eqRefl _))
      have hrhs : Δ ⊢[PRAAx]
          pw (pri (succ (var 0))) (Syn.shift X) ≐
            pw (pri (var 0)) (Syn.shift X) *
              pw (succ (var 0)) (isP (succ (var 0)) * Syn.shift X) :=
        (congrAp2 powF (.eqRefl _) (pri_succ (var 0))).eqTrans
          ((pw_mul_bases _ _ _).eqTrans (congrMul (.eqRefl _) hfac))
      exact le_congr (prod_succ' _ (var 0) (Syn.shift z)).eqSymm hrhs.eqSymm
        (Common.mul_le_mul hih hrow_le))
  have h2X : P.subst (Syn.inst (num 2 * X)) =
      le (ap2 (prodF (projectedRow unitWeight primeOnlyProfile)) (num 2 * X) z)
         (pw (pri (num 2 * X)) X) := by
    simp [P, Syn.subst_inst_shift]
  rwa [h2X] at h

/-- `E · blog A ≤ blog (A^E)` for `A ≥ 1`. -/
theorem blog_mul_le_blog_pw {A E : PTm k} (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (E * blog A) (blog (pw A E)) :=
  le_blog_of_pw_le
    (le_congr ((pw_pow (num 2) (blog A) E).eqTrans
      (congrAp2 powF (mul_comm _ _) (.eqRefl (num 2)))) (.eqRefl _)
      (pw_le_pw E (pw_blog_le hA)))

/-- `blog (A^E) ≤ E · (blog A + 1)` for `E ≥ 1`. -/
theorem blog_pw_le_mul_succ_blog {A E : PTm k} (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le (blog (pw A E)) (E * succ (blog A)) := by
  have hlt_base : Γ ⊢[PRAAx] lt A (pw (num 2) (succ (blog A))) := lt_blog_all A
  have hpow : Γ ⊢[PRAAx] lt (pw A E) (pw (pw (num 2) (succ (blog A))) E) := by
    let P : Fm PTm (k + 1) :=
      lt (pw (Syn.shift A) (var 0)) (pw (pw (num 2) (succ (blog (Syn.shift A)))) (var 0))
    have hEpos := Common.pos_of_one_le hE
    have hlt_step : ∀ {m : ℕ} {Δ : List (Fm PTm m)} {a b d : PTm m},
        (Δ ⊢[PRAAx] lt a b) → (Δ ⊢[PRAAx] le one d) →
        (Δ ⊢[PRAAx] lt (pw a d) (pw b d)) := by
      intro m Δ a b d hab hd
      let Q : Fm PTm (m + 1) := lt (pw (Syn.shift a) (succ (var 0))) (pw (Syn.shift b) (succ (var 0)))
      have hi := qfIndUpTo (Γ := Δ) (P := Q) (pred d) (lt_QF _ _)
        (by
          have h0 : Q.subst (Syn.inst zero) = lt (pw a one) (pw b one) := by
            simp [Q, Syn.subst_inst_shift]
          rw [h0]
          exact lt_congr (pw_one a).eqSymm (pw_one b).eqSymm hab)
        (by
          refine .impI ?_
          let Ξ : List (Fm PTm (m + 1)) := lt (var 0) (Syn.shift (pred d)) :: Q :: Δ.map Fm.shift
          have hsr : Q.subst (Syn.repl (succ (var 0))) =
              lt (pw (Syn.shift a) (succ (succ (var 0)))) (pw (Syn.shift b) (succ (succ (var 0)))) := by
            simp [Q, subst_repl_shift]
          rw [hsr]
          have hih : Ξ ⊢[PRAAx] lt (pw (Syn.shift a) (succ (var 0))) (pw (Syn.shift b) (succ (var 0))) :=
            Prf.hyp1
          have habs : Ξ ⊢[PRAAx] lt (Syn.shift a) (Syn.shift b) :=
            ((Order.shift_lt hab).wk : (Q :: Δ.map Fm.shift) ⊢[PRAAx] _).wk
          have hbpos : Ξ ⊢[PRAAx] le one (Syn.shift b) :=
            le_trans (Common.one_le_succ _) habs
          have h1 : Ξ ⊢[PRAAx]
              le (pw (Syn.shift a) (succ (var 0)) * Syn.shift a)
                 (pw (Syn.shift b) (succ (var 0)) * Syn.shift a) :=
            mul_le_mul_right (Syn.shift a) (le_of_lt hih)
          have h2 : Ξ ⊢[PRAAx]
              lt (pw (Syn.shift b) (succ (var 0)) * Syn.shift a)
                 (pw (Syn.shift b) (succ (var 0)) * Syn.shift b) :=
            Order.mul_lt_mul_left (pw_one_le hbpos _) habs
          exact lt_congr (pw_succ _ _).eqSymm (pw_succ _ _).eqSymm (lt_of_le_of_lt h1 h2))
      have hd_eq : Δ ⊢[PRAAx] succ (pred d) ≐ d := (Common.pos_of_one_le hd).eqSymm
      have hf : Q.subst (Syn.inst (pred d)) = lt (pw a (succ (pred d))) (pw b (succ (pred d))) := by
        simp [Q, Syn.subst_inst_shift]
      rw [hf] at hi
      exact lt_congr (congrAp2 powF hd_eq (.eqRefl a)) (congrAp2 powF hd_eq (.eqRefl b)) hi
    exact hlt_step hlt_base hE
  have hrhs : Γ ⊢[PRAAx]
      pw (pw (num 2) (succ (blog A))) E ≐ pw (num 2) (E * succ (blog A)) :=
    (pw_pow (num 2) (succ (blog A)) E).eqTrans
      (congrAp2 powF (mul_comm _ _) (.eqRefl (num 2)))
  exact blog_le_of_lt_pw_succ
    (lt_of_lt_of_le (lt_congr (.eqRefl _) hrhs hpow)
      (pw_le_pw_exp le_one_two (le_succ_self _)))

/-- `X · blog (pri X) ≤ blog Q_prime(X, 2 X)` for `X ≥ 1`. -/
theorem blog_pri_mul_le_blog_dyadic_window (X : PTm k) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (X * blog (pri X))
                  (blog (projectedProduct unitWeight primeOnlyProfile X (num 2 * X) zero)) :=
  le_trans (blog_mul_le_blog_pw (Common.one_le_of_pos (pri_pos X)))
    (AnalyticNumberTheory.GRH.blog_mono (pri_pow_le_dyadic_prime_window X hx))

/-- `blog Q_prime(X, 2 X) ≤ X · (blog (pri (2 X)) + 1)` for `X ≥ 1`. -/
theorem blog_dyadic_window_le_mul_blog_pri_succ (X : PTm k) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (blog (projectedProduct unitWeight primeOnlyProfile X (num 2 * X) zero))
                  (X * succ (blog (pri (num 2 * X)))) :=
  le_trans (AnalyticNumberTheory.GRH.blog_mono (dyadic_prime_window_le_pri_two_mul_pow X hx))
    (blog_pw_le_mul_succ_blog hx)

-- ============================================================================
-- Section 3: Reciprocal-window RiemannIPRA.RH endpoint
-- ============================================================================

/-- `RiemannIPRA.RH` from dyadic reciprocal-window bounds comparing
`blog Q_prime(rhCutoff, 2 rhCutoff)` against `rhCutoff · blog (pri rhCutoff)`
and `rhCutoff · blog (pri (2 rhCutoff))` on `largeRootRange`. -/
theorem rh_of_unweighted_dyadic_window_sandwich
    (P1 P2 P3 : PTm 1)
    (h1 : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (rhCutoff * blog (pri (num 2 * rhCutoff)))
         (blog (projectedProduct unitWeight primeOnlyProfile rhCutoff (num 2 * rhCutoff) zero) +
          rhCutoff * P1))
    (h2 : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (blog (projectedProduct unitWeight primeOnlyProfile rhCutoff (num 2 * rhCutoff) zero))
         (rhCutoff * (blog (pri rhCutoff) + blog (pri rhCutoff)) + rhCutoff * P2))
    (h3 : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (rhCutoff * (blog (pri rhCutoff) + blog (pri rhCutoff)))
         (blog (projectedProduct unitWeight primeOnlyProfile rhCutoff (num 2 * rhCutoff) zero) +
          rhCutoff * P3))
    (hbud_fwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (P1 + P2)
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))))
    (hbud_bwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (P3 + one)
         (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  have hX1 : Δ ⊢[PRAAx] le one rhCutoff := by ipra_le 𝔞 (var 0) + 99
  have hXpos := Common.pos_of_one_le hX1
  have hfwd_sc : Δ ⊢[PRAAx]
      le (rhCutoff * blog (pri (num 2 * rhCutoff)))
         (rhCutoff * ((blog (pri rhCutoff) + blog (pri rhCutoff)) + (P1 + P2))) := by
    have ht := le_trans h1 (add_le_add_right (rhCutoff * P1) h2)
    exact le_congr (.eqRefl _) (by ipra_ring) ht
  have hfwd : Δ ⊢[PRAAx]
      le (blog (pri (num 2 * rhCutoff)))
         ((blog (pri rhCutoff) + blog (pri rhCutoff)) +
          rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
            (num 1 + blog (num 2 * rhCutoff))))) :=
    le_trans (mul_le_cancel_at hXpos hfwd_sc) (add_le_add_left _ hbud_fwd)
  have hup := blog_dyadic_window_le_mul_blog_pri_succ rhCutoff hX1
  have hbwd_sc : Δ ⊢[PRAAx]
      le (rhCutoff * (blog (pri rhCutoff) + blog (pri rhCutoff)))
         (rhCutoff * (blog (pri (num 2 * rhCutoff)) + (P3 + one))) := by
    have ht := le_trans h3 (add_le_add_right (rhCutoff * P3) hup)
    exact le_congr (.eqRefl _) (by ipra_ring) ht
  have hbwd : Δ ⊢[PRAAx]
      le (blog (pri rhCutoff) + blog (pri rhCutoff))
         (blog (pri (num 2 * rhCutoff)) +
          rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
            (num 1 + blog (num 2 * rhCutoff))))) :=
    le_trans (mul_le_cancel_at hXpos hbwd_sc) (add_le_add_left _ hbud_bwd)
  exact rh_of_large_primorial_blog_bounds (absd_le hfwd hbwd)

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ReciprocalWindowPrimorialLayersRH
