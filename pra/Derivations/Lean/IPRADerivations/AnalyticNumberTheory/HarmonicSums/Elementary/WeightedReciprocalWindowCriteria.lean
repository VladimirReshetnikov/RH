import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowProjection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowPowerCost

/-!
# Parametric Weighted Reciprocal-Window Criteria

Generalization outside `GRH/` (zero `GRH/` file imports) of the weighted
reciprocal-window identities in `GRH/Primes/Windows/PrimeRemainderWindow*.lean`
to an arbitrary nonnegative weight program `w : PTm 2` (indexed at slot `i`
for prime base `p = i + 1`, matching `ReciprocalWindow.projectedRow`):

1. **Parametric Profiles & Exact Product Splits**:
   - `primeOnlyProfile`, `higherOnlyProfile`, `layersOnlyProfile`, `excessOnlyProfile`.
   - `weighted_window_split`: `Q_full = Q_prime * Q_higher`.
   - `weighted_correction_split`: `Q_corr = Q_layers * Q_excess`.
   - `weighted_prime_dvd_window` & `weighted_prime_le_window`.

2. **Parametric Initial-Segment Layer Identity**:
   - `weightedPrimeBase w`, `weightedPrimeLayers w X Y z`.
   - `weighted_prime_product_eq_full_table`: shifts `i < Y` (`p = i + 1`) to `j < Y + 1`
     using `isP 0 = 0`.
   - `weighted_prime_product_layers`: `Q_prime(w, X, Y, z) = ∏_{X < r ≤ Y} P_w(⌊XY/r⌋)`.

3. **Parametric Higher-Power Cost & Equivalence Criteria**:
   - `weighted_higher_cost_le`: `Q_higher(w, X, Y, z) ≤ Y^{4 φ m Y}` whenever
     `1 ≤ X ≤ Y`, `X ≤ m²`, and `w(i, z) ≤ 2 φ` for `i < Y`.
   - `weighted_class_le_prime_mul_cost`:
     `Q_full(w, X, Y, z) ≤ Q_prime(w, X, Y, z) * Y^{4 φ m Y}`.
   - `weightedProductBound`, `weightedLayerBound`, `weightedClassBound`,
     `weightedFactorialBound`.
   - `weighted_productBound_iff_layers`, `weighted_productBound_of_class`,
     and `weighted_factorial_iff_class`.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLcm
  (layers excess subst_layers subst_excess)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (f_zero subst_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Parametric profiles and exact product splits
-- ============================================================================

/-- Exponent profile keeping only the first prime power `p^1` (`width X Y p`). -/
def primeOnlyProfile : PTm 2 :=
  width (fstT (var 1)) (sndT (var 1)) (var 0)

/-- Exponent profile keeping only higher prime powers `p^{≥ 2}` (`higher X Y p Y`). -/
def higherOnlyProfile : PTm 2 :=
  higher (fstT (var 1)) (sndT (var 1)) (var 0) (sndT (var 1))

/-- Exponent profile keeping only the initial LCM layers (`layers p (X*Y) X`). -/
def layersOnlyProfile : PTm 2 :=
  layers (var 0) (fstT (var 1) * sndT (var 1)) (fstT (var 1))

/-- Exponent profile keeping only the tail excess (`excess p (X*Y) Y X`). -/
def excessOnlyProfile : PTm 2 :=
  excess (var 0) (fstT (var 1) * sndT (var 1)) (sndT (var 1)) (fstT (var 1))

theorem prime_only_profile_at (X Y p : PTm n) :
    Γ ⊢[PRAAx] inst2 primeOnlyProfile p (pairT X Y) ≐ width X Y p := by
  ipra_eval [primeOnlyProfile, subst_width]

theorem higher_only_profile_at (X Y p : PTm n) :
    Γ ⊢[PRAAx] inst2 higherOnlyProfile p (pairT X Y) ≐ higher X Y p Y := by
  ipra_eval [higherOnlyProfile, subst_higher]

theorem layers_only_profile_at (X Y p : PTm n) :
    Γ ⊢[PRAAx] inst2 layersOnlyProfile p (pairT X Y) ≐ layers p (X * Y) X := by
  ipra_eval [layersOnlyProfile, subst_layers]

theorem excess_only_profile_at (X Y p : PTm n) :
    Γ ⊢[PRAAx] inst2 excessOnlyProfile p (pairT X Y) ≐ excess p (X * Y) Y X := by
  ipra_eval [excessOnlyProfile, subst_excess]

/-- Generic additive split of `projectedProduct` over any profile decomposition `e = e₁ + e₂`. -/
theorem projected_product_split (w e e₁ e₂ : PTm 2) (X Y z : PTm n)
    (hadd : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (X' Y' p : PTm k),
      Δ ⊢[PRAAx] inst2 e p (pairT X' Y') ≐
        inst2 e₁ p (pairT X' Y') + inst2 e₂ p (pairT X' Y')) :
    Γ ⊢[PRAAx] projectedProduct w e X Y z ≐
      projectedProduct w e₁ X Y z * projectedProduct w e₂ X Y z := by
  unfold projectedProduct
  refine prod_mul_of ?_
  ipra_enter [_hi] using [subst_pairT]
  ipra_scope i _ Δ shifting [X, Y, z]
  let p := succ i
  let t := pairT X' Y'
  have h0 := projected_row_at (Γ := Δ) w e i z' t
  have h1 := projected_row_at (Γ := Δ) w e₁ i z' t
  have h2 := projected_row_at (Γ := Δ) w e₂ i z' t
  refine h0.eqTrans (.eqTrans ?_ (congrMul h1.eqSymm h2.eqSymm))
  refine .eqTrans ?_ (pw_add p _ _)
  refine congrAp2 powF ?_ (.eqRefl p)
  have hs := hadd (Δ := Δ) X' Y' p
  exact (congrMul (.eqRefl _) (congrMul (.eqRefl _) hs)).eqTrans (by ipra_ring)

/-- Exact split `Q_full(w, X, Y, z) = Q_prime(w, X, Y, z) * Q_higher(w, X, Y, z)`. -/
theorem weighted_window_split (w : PTm 2) (X Y z : PTm n) :
    Γ ⊢[PRAAx] projectedProduct w windowProfile X Y z ≐
      projectedProduct w primeOnlyProfile X Y z * projectedProduct w higherOnlyProfile X Y z :=
  projected_product_split w windowProfile primeOnlyProfile higherOnlyProfile X Y z
    (fun X' Y' p =>
      (window_profile_at X' Y' p).eqTrans
        (congrAdd (prime_only_profile_at X' Y' p).eqSymm (higher_only_profile_at X' Y' p).eqSymm))

/-- Exact split `Q_corr(w, X, Y, z) = Q_layers(w, X, Y, z) * Q_excess(w, X, Y, z)`. -/
theorem weighted_correction_split (w : PTm 2) (X Y z : PTm n) :
    Γ ⊢[PRAAx] projectedProduct w correctionProfile X Y z ≐
      projectedProduct w layersOnlyProfile X Y z * projectedProduct w excessOnlyProfile X Y z :=
  projected_product_split w correctionProfile layersOnlyProfile excessOnlyProfile X Y z
    (fun X' Y' p =>
      (correction_profile_at X' Y' p).eqTrans
        (congrAdd (layers_only_profile_at X' Y' p).eqSymm (excess_only_profile_at X' Y' p).eqSymm))

/-- `Q_prime(w, X, Y, z) ∣ Q_full(w, X, Y, z)`. -/
theorem weighted_prime_dvd_window (w : PTm 2) (X Y z : PTm n) :
    Γ ⊢[PRAAx] dvd (projectedProduct w primeOnlyProfile X Y z)
                   (projectedProduct w windowProfile X Y z) := by
  let a := projectedProduct w primeOnlyProfile X Y z
  have hpos : Γ ⊢[PRAAx] a ≐ succ (pred a) :=
    Common.pos_of_one_le (projected_positive w primeOnlyProfile X Y z)
  have hself : Γ ⊢[PRAAx] dvd a a :=
    dvd_congr_left hpos.eqSymm (dvd_congr hpos.eqSymm (dvd_self (pred a)))
  exact dvd_congr (weighted_window_split w X Y z).eqSymm (dvd_mul_all _ hself)

/-- `Q_prime(w, X, Y, z) ≤ Q_full(w, X, Y, z)`. -/
theorem weighted_prime_le_window (w : PTm 2) (X Y z : PTm n) :
    Γ ⊢[PRAAx] le (projectedProduct w primeOnlyProfile X Y z)
                  (projectedProduct w windowProfile X Y z) :=
  le_congr (.eqRefl _) (weighted_window_split w X Y z).eqSymm
    (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left _ (projected_positive w higherOnlyProfile X Y z)))

-- ============================================================================
-- Section 2: Parametric initial-segment layer identity
-- ============================================================================

/-- Cutoff-independent weighted prime factor `j^{isP j * w(pred j, z)}`.
At `j = 0`, `isP 0 = 0`, so the factor is `1`. -/
def weightedPrimeBase (w : PTm 2) : PTm 2 :=
  pw (var 0) (isP (var 0) * inst2 w (pred (var 0)) (var 1))

theorem weighted_prime_base_at (w : PTm 2) (j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedPrimeBase w) j z ≐ pw j (isP j * inst2 w (pred j) z) := by
  ipra_eval! [weightedPrimeBase, pw, subst_isP, subst_inst2]

/-- Initial-segment layer product `∏_{X < r ≤ Y} P_w(⌊XY/r⌋)`. -/
def weightedPrimeLayers (w : PTm 2) (X Y z : PTm n) : PTm n :=
  ap2 (prodF (layer (weightedPrimeBase w))) (monus Y X) (layerInput X Y z)

/-- Full-range prime-only factor `j^{isP j * w(pred j, z) * width X Y j}`. -/
def weightedPrimeFactor (w : PTm 2) : PTm 2 :=
  pw (var 0)
    (isP (var 0) * inst2 w (pred (var 0)) (fstT (var 1)) *
      width (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

theorem weighted_prime_factor_at (w : PTm 2) (X Y j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedPrimeFactor w) j (pairT z (pairT X Y)) ≐
      pw j (isP j * inst2 w (pred j) z * width X Y j) := by
  have heq : inst2 (weightedPrimeFactor w) j (pairT z (pairT X Y)) =
      pw j (isP j * inst2 w (pred j) (fstT (pairT z (pairT X Y))) *
        width (fstT (sndT (pairT z (pairT X Y)))) (sndT (sndT (pairT z (pairT X Y)))) j) := by
    change subst ![j, pairT z (pairT X Y)] (weightedPrimeFactor w) = _
    unfold weightedPrimeFactor
    simp only [pw, subst_ap2, PTm.subst_mul, subst_inst2, subst_width, PTm.subst_pred,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, subst_fstT, subst_sndT]
    rw [← PTm.subst_mul]
    change ap2 powF (subst ![j, pairT z (pairT X Y)] (isP (var 0)) * _ * _) j = _
    rw [subst_isP]
    rfl
  rw [heq]
  have r := snd_pair (Γ := Γ) z (pairT X Y)
  have hw_eq : Γ ⊢[PRAAx] inst2 w (pred j) (fstT (pairT z (pairT X Y))) ≐ inst2 w (pred j) z :=
    congrInst2 w (.eqRefl (pred j)) (fst_pair z (pairT X Y))
  have hwid_eq : Γ ⊢[PRAAx]
      width (fstT (sndT (pairT z (pairT X Y)))) (sndT (sndT (pairT z (pairT X Y)))) j ≐ width X Y j := by
    unfold width
    exact congrMonus
      (congrAp2 quoF (congrMul r.fstE r.sndE)
        (congrAdd r.fstE (congrMonus (.eqRefl j) r.fstE)))
      r.fstE
  exact congrAp2 powF (congrMul (congrMul (.eqRefl (isP j)) hw_eq) hwid_eq) (.eqRefl j)

/-- Reindex `Q_prime(w, X, Y, z)` from `i < Y` (`p = i + 1`) to `j < Y + 1`. -/
theorem weighted_prime_product_eq_full_table (w : PTm 2) (X Y z : PTm n) :
    Γ ⊢[PRAAx] projectedProduct w primeOnlyProfile X Y z ≐
      ap2 (prodF (weightedPrimeFactor w)) (succ Y) (pairT z (pairT X Y)) := by
  let t := pairT z (pairT X Y)
  have hzero : Γ ⊢[PRAAx] inst2 (weightedPrimeFactor w) zero t ≐ one :=
    (weighted_prime_factor_at w X Y zero z).eqTrans
      ((congrAp2 powF
        (mul_eq_zero_of_left (mul_eq_zero_of_left Mobius.isP_zero))
        (.eqRefl zero)).eqTrans (pw_zero zero))
  have hstart : Γ ⊢[PRAAx] ap2 (prodF (weightedPrimeFactor w)) (succ Y) t ≐
      ap2 (prodF (offB (weightedPrimeFactor w))) Y (pairT one t) := by
    have hsplit : Γ ⊢[PRAAx] ap2 (prodF (weightedPrimeFactor w)) (succ Y) t ≐
        ap2 (prodF (weightedPrimeFactor w)) one t *
          ap2 (prodF (offB (weightedPrimeFactor w))) Y (pairT one t) :=
      prod_split_of_eq (weightedPrimeFactor w) (x := t)
        ((succ_eq_add_one Y).eqTrans (add_comm Y one))
    have h1 := (prod_succ' (weightedPrimeFactor w) zero t).eqTrans
      ((congrMul (prod_zero _ t) hzero).eqTrans (one_mul one))
    exact hsplit.eqTrans ((congrMul h1 (.eqRefl _)).eqTrans (one_mul _))
  refine Prf.eqTrans ?_ hstart.eqSymm
  unfold projectedProduct
  dsimp only [t]
  ipra_prod_congr [_hi] using [subst_pairT, one]
  ipra_scope i _ Δ shifting [X, Y, z]
  let t' := pairT z' (pairT X' Y')
  have hidx : Δ ⊢[PRAAx] one + i ≐ succ i :=
    (add_comm one i).eqTrans (succ_eq_add_one i).eqSymm
  have hl := (projected_row_at (Γ := Δ) w primeOnlyProfile i z' (pairT X' Y')).eqTrans
    (congrAp2 powF
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) (prime_only_profile_at X' Y' (succ i))))
      (.eqRefl (succ i)))
  have hpred : Δ ⊢[PRAAx] inst2 w (pred (succ i)) z' ≐ inst2 w i z' :=
    congrInst2 w (pred_succ i) (.eqRefl z')
  have hr := (inst2_offB_pair (weightedPrimeFactor w) i one t').eqTrans
    ((congrInst2 (weightedPrimeFactor w) hidx (.eqRefl t')).eqTrans
      ((weighted_prime_factor_at w X' Y' (succ i) z').eqTrans
        (congrAp2 powF (congrMul (congrMul (.eqRefl _) hpred) (.eqRefl _)) (.eqRefl (succ i)))))
  exact hl.eqTrans ((congrAp2 powF (mul_assoc _ _ _).eqSymm (.eqRefl (succ i))).eqTrans hr.eqSymm)

/-- Parametric initial-segment layer identity:
`Q_prime(w, X, Y, z) = ∏_{X < r ≤ Y} P_w(⌊XY/r⌋)` for `1 ≤ X ≤ Y`. -/
theorem weighted_prime_product_layers (w : PTm 2) (X Y z : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] projectedProduct w primeOnlyProfile X Y z ≐ weightedPrimeLayers w X Y z := by
  refine (weighted_prime_product_eq_full_table w X Y z).eqTrans ?_
  refine product_layers_of (weightedPrimeFactor w) (weightedPrimeBase w)
    X Y (pairT z (pairT X Y)) z hx hxy ?_
  ipra_enter [_hj] using [subst_pairT]
  ipra_scope j _ Δ shifting [X, Y, z]
  exact (weighted_prime_factor_at w X' Y' j z').eqTrans
    ((pw_pow j (isP j * inst2 w (pred j) z') (width X' Y' j)).eqSymm.eqTrans
      (congrAp2 powF (.eqRefl _) (weighted_prime_base_at w j z').eqSymm))

-- ============================================================================
-- Section 3: Parametric higher-power cost and class-to-prime reduction
-- ============================================================================

/-- Higher-power cost bound for any weight program bounded by `2 φ` on `i < Y`:
`Q_higher(w, X, Y, z) ≤ Y^{4 φ m Y}` for `1 ≤ X ≤ Y`, `X ≤ m²`. -/
theorem weighted_higher_cost_le (w : PTm 2) (X Y z m φ : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (rank : Γ ⊢[PRAAx] le X (m * m))
    (hw : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Y) ⟶
      le (inst2 w (var 0) (Syn.shift z)) (two * Syn.shift φ))) :
    Γ ⊢[PRAAx] le (projectedProduct w higherOnlyProfile X Y z)
                  (pw Y (num 4 * φ * m * Y)) := by
  have hy := le_trans hx hxy
  have h := product_le (projectedRow w higherOnlyProfile)
    (pairT z (pairT X Y)) X Y m (two * φ) Y hx hy rank ?_
  · exact le_congr (.eqRefl _) (congrAp2 powF (by ipra_ring) (.eqRefl Y)) h
  · ipra_enter [hi] with [hx, hy] using [subst_pairT, two, one, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero]
    ipra_scope i _ Δ shifting [X, Y, z, φ]
    let p := succ i
    have hrow := projected_row_at (Γ := Δ) w higherOnlyProfile i z' (pairT X' Y')
    have hprof := higher_only_profile_at (Γ := Δ) X' Y' p
    have hwi : Δ ⊢[PRAAx] le (inst2 w i z') (two * φ') := hw.allOpen.wk.impE hi
    have hwt : Δ ⊢[PRAAx] le (isP p * (inst2 w i z' * higher X' Y' p Y'))
        ((two * φ') * higher X' Y' p Y') := by
      refine le_congr (mul_assoc _ _ _) (.eqRefl _) (mul_le_mul_right (higher X' Y' p Y') ?_)
      ipra_cases (isP_01 p) as [off, on] with [hwi]
      · exact le_congr (mul_eq_zero_of_left off).eqSymm (.eqRefl _) (zero_le _)
      · exact le_congr ((congrMul on (.eqRefl _)).eqTrans (one_mul _)).eqSymm (.eqRefl _) hwi
    exact le_congr
      (hrow.eqTrans (congrAp2 powF (congrMul (.eqRefl _) (congrMul (.eqRefl _) hprof)) (.eqRefl p))).eqSymm
      (.eqRefl _)
      (weighted_power_le X' Y' p Y' (two * φ') _ hx hy (Common.one_le_succ i) hwt)

/-- Full-window to prime-only comparison:
`Q_full(w, X, Y, z) ≤ Q_prime(w, X, Y, z) · Y^{4 φ m Y}`. -/
theorem weighted_class_le_prime_mul_cost (w : PTm 2) (X Y z m φ : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (rank : Γ ⊢[PRAAx] le X (m * m))
    (hw : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Y) ⟶
      le (inst2 w (var 0) (Syn.shift z)) (two * Syn.shift φ))) :
    Γ ⊢[PRAAx] le (projectedProduct w windowProfile X Y z)
                  (projectedProduct w primeOnlyProfile X Y z * pw Y (num 4 * φ * m * Y)) :=
  le_congr (weighted_window_split w X Y z).eqSymm (.eqRefl _)
    (mul_le_mul_left _ (weighted_higher_cost_le w X Y z m φ hx hxy rank hw))

/-- Parametric prime-only window product inequality `Y^{XY} ≤ Q_prime · X^{XY} · 2^{m Y a^{106}}`. -/
def weightedProductBound (w : PTm 2) (X Y z a m : PTm n) : Fm PTm n :=
  le (pw Y (X * Y))
     (projectedProduct w primeOnlyProfile X Y z * pw X (X * Y) * pw two (allowance m Y a))

/-- Parametric initial-segment layer inequality. -/
def weightedLayerBound (w : PTm 2) (X Y z a m : PTm n) : Fm PTm n :=
  le (pw Y (X * Y))
     (weightedPrimeLayers w X Y z * pw X (X * Y) * pw two (allowance m Y a))

/-- Parametric full-window (class) inequality `Y^{XY} ≤ Q_full · X^{XY} · 2^{m Y a^{105}}`. -/
def weightedClassBound (w : PTm 2) (X Y z a m : PTm n) : Fm PTm n :=
  le (pw Y (X * Y))
     (projectedProduct w windowProfile X Y z * pw X (X * Y) * pw two (classAllowance m Y a))

/-- Parametric factorial inequality `Q_corr · Y^{XY} ≤ Q_fact · X^{XY} · 2^{m Y a^{105}}`. -/
def weightedFactorialBound (w : PTm 2) (X Y z a m : PTm n) : Fm PTm n :=
  le (projectedProduct w correctionProfile X Y z * pw Y (X * Y))
     (projectedProduct w factorialProfile X Y z * pw X (X * Y) * pw two (classAllowance m Y a))

/-- Equivalence between `weightedLayerBound` and `weightedProductBound` for `1 ≤ X ≤ Y`. -/
theorem weighted_productBound_iff_layers (w : PTm 2) (X Y z a m : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] Fm.iff (weightedLayerBound w X Y z a m) (weightedProductBound w X Y z a m) := by
  have heq := congrMul (congrMul (weighted_prime_product_layers w X Y z hx hxy) (.eqRefl (pw X (X * Y))))
    (.eqRefl (pw two (allowance m Y a)))
  exact .andI
    (.impI (le_congr (.eqRefl _) heq.wk.eqSymm Prf.hyp0))
    (.impI (le_congr (.eqRefl _) heq.wk Prf.hyp0))

/-- Full-window bound at `a^{105}` implies prime-only bound at `a^{106}`. -/
theorem weighted_productBound_of_class (w : PTm 2) (X Y z a m φ : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (rank : Γ ⊢[PRAAx] le X (m * m)) (ha : Γ ⊢[PRAAx] le (num 4) a)
    (hφ : Γ ⊢[PRAAx] le φ (pw a (num 6)))
    (hy : Γ ⊢[PRAAx] le Y (pw (num 9) (pw a (num 4))))
    (hw : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Y) ⟶
      le (inst2 w (var 0) (Syn.shift z)) (two * Syn.shift φ)))
    (bound : Γ ⊢[PRAAx] weightedClassBound w X Y z a m) :
    Γ ⊢[PRAAx] weightedProductBound w X Y z a m :=
  remove_extra Y a m φ
    (projectedProduct w primeOnlyProfile X Y z)
    (projectedProduct w windowProfile X Y z)
    (pw X (X * Y)) (pw Y (X * Y))
    ha hφ hy (weighted_class_le_prime_mul_cost w X Y z m φ hx hxy rank hw) bound

/-- Equivalence between `weightedFactorialBound` and `weightedClassBound` for `1 ≤ X ≤ Y`. -/
theorem weighted_factorial_iff_class (w : PTm 2) (X Y z a m : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] Fm.iff (weightedFactorialBound w X Y z a m) (weightedClassBound w X Y z a m) := by
  let C := projectedProduct w correctionProfile X Y z
  let A := pw X (X * Y)
  let B := pw two (classAllowance m Y a)
  have hCpos := Common.pos_of_one_le (projected_positive (Γ := Γ) w correctionProfile X Y z)
  have hscale : Γ ⊢[PRAAx]
      projectedProduct w factorialProfile X Y z * A * B ≐
        C * (projectedProduct w windowProfile X Y z * A * B) :=
    (congrMul (congrMul (projected_factorial w X Y z hx hxy) (.eqRefl A)) (.eqRefl B)).eqTrans
      (by ipra_ring)
  refine .andI (.impI ?_) (.impI ?_)
  · exact mul_le_cancel_at hCpos.wk (le_congr (.eqRefl _) hscale.wk Prf.hyp0)
  · exact le_congr (.eqRefl _) hscale.wk.eqSymm (mul_le_mul_left C Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
