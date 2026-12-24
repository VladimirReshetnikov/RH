import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.WeightedReciprocalWindowCriteria
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DyadicShellGainLowerBounds

/-! # Bridging schedule bounds to `WeightedReciprocalWindowCriteria`

Connects the schedule and dyadic-shell lower bounds of
`ScheduleWindowReciprocalBounds` and `DyadicShellScheduleBounds` directly to
`ReciprocalWindow.weightedPrimeBase`, `weightedPrimeLayers`, `projectedProduct`,
`weightedLayerBound`, `weightedProductBound`, `weightedClassBound`, and
`weightedFactorialBound` for an arbitrary nonnegative weight program `w_prog : PTm 2`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open ReciprocalWindow
  (width layer layerInput remaining product_layers allowance classAllowance
   projectedProduct primeOnlyProfile windowProfile correctionProfile factorialProfile
   weightedPrimeBase weighted_prime_base_at weightedPrimeLayers
   weighted_prime_product_layers weighted_prime_le_window
   weightedLayerBound weightedProductBound weightedClassBound weightedFactorialBound
   weighted_productBound_iff_layers weighted_factorial_iff_class)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)
open WeightedSelection (base denominator weight selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Positivity and selected lower bounds for `weightedPrimeBase`
-- ============================================================================

/-- Every entry of `weightedPrimeBase w` is at least `1` (at `j = 0`, `isP 0 = 0`
gives `0^0 = 1`; at `j ≥ 1`, `j^e ≥ 1`). -/
theorem weightedPrimeBase_pos (w : PTm 2) (j z : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 (weightedPrimeBase w) j z) := by
  ipra_cases (zero_or_succ j) as [hz, hs]
  · have heq : (j ≐ zero) :: Γ ⊢[PRAAx] inst2 (weightedPrimeBase w) j z ≐ one :=
      (weighted_prime_base_at w j z).eqTrans
        ((Combinatorics.BinomialTheorem.congrPw hz
          (mul_eq_zero_of_left ((Mobius.congrIsP hz).eqTrans Mobius.isP_zero))).eqTrans
          (pw_zero zero))
    exact le_congr (.eqRefl one) heq.eqSymm (le_refl one)
  · have hj1 : (j ≐ succ (pred j)) :: Γ ⊢[PRAAx] le one j :=
      le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ (pred j))
    exact le_congr (.eqRefl one) (weighted_prime_base_at w j z).eqSymm
      (pw_one_le hj1 (isP j * inst2 w (pred j) z))

/-- On a prime slot `j = succ (succ i)` with weight at least `K`,
`j^K ≤ inst2 (weightedPrimeBase w) j z`. -/
theorem weightedPrimeBase_sel_lower (w : PTm 2) {i K z : PTm n}
    (hp : Γ ⊢[PRAAx] isP (succ (succ i)) ≐ one)
    (hw : Γ ⊢[PRAAx] le K (inst2 w (succ i) z)) :
    Γ ⊢[PRAAx] le (pw (succ (succ i)) K) (inst2 (weightedPrimeBase w) (succ (succ i)) z) := by
  have heq : Γ ⊢[PRAAx]
      inst2 (weightedPrimeBase w) (succ (succ i)) z ≐
      pw (succ (succ i)) (inst2 w (succ i) z) :=
    (weighted_prime_base_at w (succ (succ i)) z).eqTrans
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl (succ (succ i)))
        ((congrMul hp (congrInst2 w (pred_succ (succ i)) (.eqRefl z))).eqTrans (one_mul _)))
  exact le_congr (.eqRefl _) heq.eqSymm (pw_le_pw_exp (Common.one_le_succ (succ i)) hw)

-- ============================================================================
-- Section 2: Schedule accumulation into `weightedPrimeLayers` / `projectedProduct`
-- ============================================================================

/-- Additive dyadic-exponent schedule bound into `weightedPrimeLayers`. -/
theorem schedule_dyadic_sum_le_weightedPrimeLayers {D : PRAModel} {x : D.V}
    (w_prog u gain : PTm 2) {X Y S z_u z_g z_w : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (inst2 u S z_u) (succ Y) ∈ theory D x)
    (hgain : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 gain k z_g))
        (windowRemaining (weightedPrimeBase w_prog) X Y
          (inst2 u k z_u) (inst2 u (succ k) z_u) z_w) ∈ theory D x) :
    le (pw two (ap2 (sumF gain) S z_g)) (weightedPrimeLayers w_prog X Y z_w) ∈ theory D x :=
  layers_of_schedule_dyadic_sum_le (weightedPrimeBase w_prog) u gain hx hxy hmono hSY
    (fun j _ => of_derivation .nil (weightedPrimeBase_pos w_prog j z_w)) hgain

/-- Additive dyadic-exponent schedule bound into `projectedProduct w_prog primeOnlyProfile`. -/
theorem schedule_dyadic_sum_le_projected_prime {D : PRAModel} {x : D.V}
    (w_prog u gain : PTm 2) {X Y S z_u z_g z_w : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (inst2 u S z_u) (succ Y) ∈ theory D x)
    (hgain : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 gain k z_g))
        (windowRemaining (weightedPrimeBase w_prog) X Y
          (inst2 u k z_u) (inst2 u (succ k) z_u) z_w) ∈ theory D x) :
    le (pw two (ap2 (sumF gain) S z_g))
      (projectedProduct w_prog primeOnlyProfile X Y z_w) ∈ theory D x := by
  have hl := schedule_dyadic_sum_le_weightedPrimeLayers w_prog u gain hx hxy hmono hSY hgain
  ipra_derive [hl, hx, hxy]
  exact le_congr (.eqRefl _) (weighted_prime_product_layers w_prog X Y z_w hx hxy).eqSymm hl

/-- Additive dyadic-exponent schedule bound into `projectedProduct w_prog windowProfile`. -/
theorem schedule_dyadic_sum_le_projected_window {D : PRAModel} {x : D.V}
    (w_prog u gain : PTm 2) {X Y S z_u z_g z_w : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (inst2 u S z_u) (succ Y) ∈ theory D x)
    (hgain : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 gain k z_g))
        (windowRemaining (weightedPrimeBase w_prog) X Y
          (inst2 u k z_u) (inst2 u (succ k) z_u) z_w) ∈ theory D x) :
    le (pw two (ap2 (sumF gain) S z_g))
      (projectedProduct w_prog windowProfile X Y z_w) ∈ theory D x := by
  have hp := schedule_dyadic_sum_le_projected_prime w_prog u gain hx hxy hmono hSY hgain
  ipra_derive [hp]
  exact le_trans hp (weighted_prime_le_window w_prog X Y z_w)

-- ============================================================================
-- Section 3: Exact degree-canceling schedule and dyadic-shell projections
-- ============================================================================

/-- Exact degree-canceling schedule bound into `projectedProduct w_prog primeOnlyProfile`. -/
theorem natEuler_schedule_doubling_le_projected_prime_exact {D : PRAModel} {x : D.V}
    (w_prog G u M_sched X_sched E_sched gain : PTm 2)
    {X Y S z_u z_g z_sel z_w m_deg : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (two + inst2 u S z_u) (succ Y) ∈ theory D x)
    (hcap : ∀ k, lt k S ∈ theory D x →
      le (two + inst2 u (succ k) z_u) (succ (inst2 M_sched k z_g)) ∈ theory D x)
    (hgain_eq : ∀ k, lt k S ∈ theory D x →
      (inst2 gain k z_g ≐
        inst2 X_sched k z_g * inst2 E_sched k z_g * width X Y (inst2 M_sched k z_g)) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 X_sched k z_g * inst2 E_sched k z_g))
        (pw (windowSelectedProduct natEulerTable G (inst2 u k z_u) (inst2 u (succ k) z_u) z_sel)
          (two * m_deg)) ∈ theory D x)
    (h_prime : ∀ i, lt i (inst2 u S z_u) ∈ theory D x → selected D x G i z_sel →
      (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 u S z_u) ∈ theory D x → selected D x G i z_sel →
      le (two * m_deg) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (ap2 (sumF gain) S z_g))
      (projectedProduct w_prog primeOnlyProfile X Y z_w) ∈ theory D x := by
  have hl := natEuler_schedule_doubling_le_layers_exact
    G (weightedPrimeBase w_prog) u M_sched X_sched E_sched gain
    hx hxy hmono hSY hcap hgain_eq hdoub
    (fun j _ => of_derivation .nil (weightedPrimeBase_pos w_prog j z_w))
    (fun i hi hsel => by
      have hp := h_prime i hi hsel
      have hw := h_weight i hi hsel
      ipra_derive [hp, hw]
      exact weightedPrimeBase_sel_lower w_prog hp hw)
  ipra_derive [hl, hx, hxy]
  exact le_congr (.eqRefl _) (weighted_prime_product_layers w_prog X Y z_w hx hxy).eqSymm hl

/-- Exact degree-canceling schedule bound into `projectedProduct w_prog windowProfile`. -/
theorem natEuler_schedule_doubling_le_projected_window_exact {D : PRAModel} {x : D.V}
    (w_prog G u M_sched X_sched E_sched gain : PTm 2)
    {X Y S z_u z_g z_sel z_w m_deg : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (two + inst2 u S z_u) (succ Y) ∈ theory D x)
    (hcap : ∀ k, lt k S ∈ theory D x →
      le (two + inst2 u (succ k) z_u) (succ (inst2 M_sched k z_g)) ∈ theory D x)
    (hgain_eq : ∀ k, lt k S ∈ theory D x →
      (inst2 gain k z_g ≐
        inst2 X_sched k z_g * inst2 E_sched k z_g * width X Y (inst2 M_sched k z_g)) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (pw two (inst2 X_sched k z_g * inst2 E_sched k z_g))
        (pw (windowSelectedProduct natEulerTable G (inst2 u k z_u) (inst2 u (succ k) z_u) z_sel)
          (two * m_deg)) ∈ theory D x)
    (h_prime : ∀ i, lt i (inst2 u S z_u) ∈ theory D x → selected D x G i z_sel →
      (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 u S z_u) ∈ theory D x → selected D x G i z_sel →
      le (two * m_deg) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (ap2 (sumF gain) S z_g))
      (projectedProduct w_prog windowProfile X Y z_w) ∈ theory D x := by
  have hp := natEuler_schedule_doubling_le_projected_prime_exact
    w_prog G u M_sched X_sched E_sched gain hx hxy hmono hSY hcap hgain_eq hdoub h_prime h_weight
  ipra_derive [hp]
  exact le_trans hp (weighted_prime_le_window w_prog X Y z_w)

/-- End-to-end complementary Euler dyadic-shell bound into `projectedProduct w_prog primeOnlyProfile`. -/
theorem dyadicShell_of_complementary_euler_le_projected_prime_exact {D : PRAModel} {x : D.V}
    (w_prog H Sel G L₀ L₁ A₀ A₁ B₀ B₁ : PTm 2)
    {X Y E₀ S z_c z_sel z_w m_deg : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hL₀ : ∀ k, lt k S ∈ theory D x → le one (inst2 L₀ k z_c) ∈ theory D x)
    (hL₁ : ∀ k, lt k S ∈ theory D x → le one (inst2 L₁ k z_c) ∈ theory D x)
    (hC_pos : ∀ k, lt k S ∈ theory D x →
      le one (inst2 A₁ k z_c * inst2 A₁ k z_c * inst2 B₀ k z_c * inst2 B₀ k z_c *
        inst2 A₀ k z_c * inst2 B₁ k z_c * inst2 L₀ k z_c) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (two * (inst2 A₁ k z_c * inst2 A₁ k z_c * inst2 B₀ k z_c * inst2 B₀ k z_c *
          inst2 A₀ k z_c * inst2 B₁ k z_c * inst2 L₀ k z_c))
        (inst2 L₁ k z_c) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 dyadicEulerSchedule (succ k) E₀) ∈ theory D x →
        le (inst2 dyadicEulerSchedule k E₀) i ∈ theory D x →
        selected D x H i z_sel → selected D x Sel i z_sel ∨ selected D x G i z_sel)
    (low_H₁ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₁ k z_c * pw (denominator natEulerTable (inst2 dyadicEulerSchedule (succ k) E₀) z_sel) m_deg)
        (inst2 A₁ k z_c * pw (weight natEulerTable H (inst2 dyadicEulerSchedule (succ k) E₀) z_sel) m_deg)
        ∈ theory D x)
    (up_H₀ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable H (inst2 dyadicEulerSchedule k E₀) z_sel) m_deg)
        (inst2 B₀ k z_c * inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z_sel) m_deg)
        ∈ theory D x)
    (up_S₁ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule (succ k) E₀) z_sel) (two * m_deg))
        (inst2 B₁ k z_c * inst2 L₁ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule (succ k) E₀) z_sel) (two * m_deg))
        ∈ theory D x)
    (low_S₀ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z_sel) (two * m_deg))
        (inst2 A₀ k z_c *
          pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule k E₀) z_sel) (two * m_deg))
        ∈ theory D x)
    (h_prime : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x →
      selected D x G i z_sel → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x →
      selected D x G i z_sel → le (two * m_deg) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (dyadicShellGainSum X Y E₀ S))
      (projectedProduct w_prog primeOnlyProfile X Y z_w) ∈ theory D x := by
  have hl := dyadicShell_of_complementary_euler_le_layers_exact
    H Sel G (weightedPrimeBase w_prog) L₀ L₁ A₀ A₁ B₀ B₁
    hx hxy hE₀ hSY hL₀ hL₁ hC_pos hdoub cover low_H₁ up_H₀ up_S₁ low_S₀
    (fun j _ => of_derivation .nil (weightedPrimeBase_pos w_prog j z_w))
    (fun i hi hsel => by
      have hp := h_prime i hi hsel
      have hw := h_weight i hi hsel
      ipra_derive [hp, hw]
      exact weightedPrimeBase_sel_lower w_prog hp hw)
  ipra_derive [hl, hx, hxy]
  exact le_congr (.eqRefl _) (weighted_prime_product_layers w_prog X Y z_w hx hxy).eqSymm hl

/-- End-to-end complementary Euler dyadic-shell bound into `projectedProduct w_prog windowProfile`. -/
theorem dyadicShell_of_complementary_euler_le_projected_window_exact {D : PRAModel} {x : D.V}
    (w_prog H Sel G L₀ L₁ A₀ A₁ B₀ B₁ : PTm 2)
    {X Y E₀ S z_c z_sel z_w m_deg : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hL₀ : ∀ k, lt k S ∈ theory D x → le one (inst2 L₀ k z_c) ∈ theory D x)
    (hL₁ : ∀ k, lt k S ∈ theory D x → le one (inst2 L₁ k z_c) ∈ theory D x)
    (hC_pos : ∀ k, lt k S ∈ theory D x →
      le one (inst2 A₁ k z_c * inst2 A₁ k z_c * inst2 B₀ k z_c * inst2 B₀ k z_c *
        inst2 A₀ k z_c * inst2 B₁ k z_c * inst2 L₀ k z_c) ∈ theory D x)
    (hdoub : ∀ k, lt k S ∈ theory D x →
      le (two * (inst2 A₁ k z_c * inst2 A₁ k z_c * inst2 B₀ k z_c * inst2 B₀ k z_c *
          inst2 A₀ k z_c * inst2 B₁ k z_c * inst2 L₀ k z_c))
        (inst2 L₁ k z_c) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 dyadicEulerSchedule (succ k) E₀) ∈ theory D x →
        le (inst2 dyadicEulerSchedule k E₀) i ∈ theory D x →
        selected D x H i z_sel → selected D x Sel i z_sel ∨ selected D x G i z_sel)
    (low_H₁ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₁ k z_c * pw (denominator natEulerTable (inst2 dyadicEulerSchedule (succ k) E₀) z_sel) m_deg)
        (inst2 A₁ k z_c * pw (weight natEulerTable H (inst2 dyadicEulerSchedule (succ k) E₀) z_sel) m_deg)
        ∈ theory D x)
    (up_H₀ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable H (inst2 dyadicEulerSchedule k E₀) z_sel) m_deg)
        (inst2 B₀ k z_c * inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z_sel) m_deg)
        ∈ theory D x)
    (up_S₁ : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule (succ k) E₀) z_sel) (two * m_deg))
        (inst2 B₁ k z_c * inst2 L₁ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule (succ k) E₀) z_sel) (two * m_deg))
        ∈ theory D x)
    (low_S₀ : ∀ k, lt k S ∈ theory D x →
      le (inst2 L₀ k z_c *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z_sel) (two * m_deg))
        (inst2 A₀ k z_c *
          pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule k E₀) z_sel) (two * m_deg))
        ∈ theory D x)
    (h_prime : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x →
      selected D x G i z_sel → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x →
      selected D x G i z_sel → le (two * m_deg) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (dyadicShellGainSum X Y E₀ S))
      (projectedProduct w_prog windowProfile X Y z_w) ∈ theory D x := by
  have hp := dyadicShell_of_complementary_euler_le_projected_prime_exact
    w_prog H Sel G L₀ L₁ A₀ A₁ B₀ B₁ hx hxy hE₀ hSY hL₀ hL₁ hC_pos hdoub cover low_H₁ up_H₀
    up_S₁ low_S₀ h_prime h_weight
  ipra_derive [hp]
  exact le_trans hp (weighted_prime_le_window w_prog X Y z_w)

-- ============================================================================
-- Section 4: Deriving `weighted{Layer,Product,Class,Factorial}Bound`
-- ============================================================================

/-- Derive `weightedLayerBound` from a dyadic-gain lower bound on `weightedPrimeLayers`. -/
theorem weightedLayerBound_of_gain_le (w : PTm 2) {X Y z a m G_sum : PTm n}
    (hg : Γ ⊢[PRAAx] le (pw two G_sum) (weightedPrimeLayers w X Y z))
    (hcov : Γ ⊢[PRAAx] le (pw Y (X * Y)) (pw X (X * Y) * pw two (G_sum + allowance m Y a))) :
    Γ ⊢[PRAAx] weightedLayerBound w X Y z a m := by
  unfold weightedLayerBound
  have hrearr : Γ ⊢[PRAAx]
      pw X (X * Y) * pw two (G_sum + allowance m Y a) ≐
      pw two G_sum * pw X (X * Y) * pw two (allowance m Y a) :=
    (congrMul (.eqRefl _) (pw_add two G_sum (allowance m Y a))).eqTrans (by ipra_ring)
  exact le_trans (le_congr (.eqRefl _) hrearr hcov)
    (mul_le_mul_right (pw two (allowance m Y a)) (mul_le_mul_right (pw X (X * Y)) hg))

/-- Derive `weightedProductBound` from a dyadic-gain lower bound on `weightedPrimeLayers`. -/
theorem weightedProductBound_of_gain_le (w : PTm 2) {X Y z a m G_sum : PTm n}
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (hg : Γ ⊢[PRAAx] le (pw two G_sum) (weightedPrimeLayers w X Y z))
    (hcov : Γ ⊢[PRAAx] le (pw Y (X * Y)) (pw X (X * Y) * pw two (G_sum + allowance m Y a))) :
    Γ ⊢[PRAAx] weightedProductBound w X Y z a m :=
  (weighted_productBound_iff_layers w X Y z a m hx hxy).andE₁.impE
    (weightedLayerBound_of_gain_le w hg hcov)

/-- Derive `weightedClassBound` from a dyadic-gain lower bound on `projectedProduct primeOnlyProfile`. -/
theorem weightedClassBound_of_gain_le (w : PTm 2) {X Y z a m G_sum : PTm n}
    (hg : Γ ⊢[PRAAx] le (pw two G_sum) (projectedProduct w primeOnlyProfile X Y z))
    (hcov : Γ ⊢[PRAAx] le (pw Y (X * Y)) (pw X (X * Y) * pw two (G_sum + classAllowance m Y a))) :
    Γ ⊢[PRAAx] weightedClassBound w X Y z a m := by
  unfold weightedClassBound
  have hrearr : Γ ⊢[PRAAx]
      pw X (X * Y) * pw two (G_sum + classAllowance m Y a) ≐
      pw two G_sum * pw X (X * Y) * pw two (classAllowance m Y a) :=
    (congrMul (.eqRefl _) (pw_add two G_sum (classAllowance m Y a))).eqTrans (by ipra_ring)
  have hwin : Γ ⊢[PRAAx] le (pw two G_sum) (projectedProduct w windowProfile X Y z) :=
    le_trans hg (weighted_prime_le_window w X Y z)
  exact le_trans (le_congr (.eqRefl _) hrearr hcov)
    (mul_le_mul_right (pw two (classAllowance m Y a)) (mul_le_mul_right (pw X (X * Y)) hwin))

/-- Derive `weightedFactorialBound` from a dyadic-gain lower bound on `projectedProduct primeOnlyProfile`. -/
theorem weightedFactorialBound_of_gain_le (w : PTm 2) {X Y z a m G_sum : PTm n}
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (hg : Γ ⊢[PRAAx] le (pw two G_sum) (projectedProduct w primeOnlyProfile X Y z))
    (hcov : Γ ⊢[PRAAx] le (pw Y (X * Y)) (pw X (X * Y) * pw two (G_sum + classAllowance m Y a))) :
    Γ ⊢[PRAAx] weightedFactorialBound w X Y z a m :=
  (weighted_factorial_iff_class w X Y z a m hx hxy).andE₂.impE
    (weightedClassBound_of_gain_le w hg hcov)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
