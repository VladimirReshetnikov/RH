import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SquaringShellScheduleBounds

/-! # Uniform-constant geometric-exponent shell bounds (zero `hdoub` hypothesis)

Connects `SquaringShellScheduleBounds` directly to fixed-constant
`SplitPrimeEstimates`-style Mertens brackets (`A₀, A₁, B₀, B₁` independent of
the shell index `k`) at binary-exponent scale `L_k = E₀ · R^k` by setting

```
R := autoGeomRatio A₀ A₁ B₀ B₁ = 2 · (A₁² · B₀² · A₀ · B₁).
```

This discharges the per-shell doubling hypothesis `hdoub` identically
(`2 · C · L_k = L_{k+1}`), establishes closed-form single-shell and sub-cutoff
lower bounds on `geomShellGainSum`, and derives `ReciprocalWindow.weightedProductBound`
without any per-shell `hdoub` assumption.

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
  (width layer layerInput remaining product_layers
   projectedProduct primeOnlyProfile windowProfile
   weightedPrimeBase weightedPrimeLayers weighted_prime_product_layers weighted_prime_le_window
   allowance weightedProductBound)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT le_maxT_l le_maxT_r maxT_le)
open WeightedSelection (base denominator weight selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Automatic geometric ratio and exact `hdoub` identity
-- ============================================================================

/-- Automatic geometric-exponent ratio `R = 2 · (A₁² · B₀² · A₀ · B₁)` matching
fixed-constant complementary Euler Mertens brackets. -/
def autoGeomRatio (A₀ A₁ B₀ B₁ : PTm n) : PTm n :=
  two * (A₁ * A₁ * B₀ * B₀ * A₀ * B₁)

private theorem one_le_two_ug : Γ ⊢[PRAAx] le one two := le_succ_self one

private theorem one_le_mul_ug {a b : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) :=
  le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul ha hb)

private theorem one_le_err_prod {A₀ A₁ B₀ B₁ : PTm n}
    (hA₀ : Γ ⊢[PRAAx] le one A₀) (hA₁ : Γ ⊢[PRAAx] le one A₁)
    (hB₀ : Γ ⊢[PRAAx] le one B₀) (hB₁ : Γ ⊢[PRAAx] le one B₁) :
    Γ ⊢[PRAAx] le one (A₁ * A₁ * B₀ * B₀ * A₀ * B₁) :=
  one_le_mul_ug (one_le_mul_ug (one_le_mul_ug (one_le_mul_ug
    (one_le_mul_ug hA₁ hA₁) hB₀) hB₀) hA₀) hB₁

private theorem congrMaxT_ug {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a')
    (hb : Γ ⊢[PRAAx] b ≐ b') : Γ ⊢[PRAAx] maxT a b ≐ maxT a' b' :=
  le_antisymm
    (maxT_le (le_congr ha.eqSymm (.eqRefl _) (le_maxT_l a' b'))
      (le_congr hb.eqSymm (.eqRefl _) (le_maxT_r a' b')))
    (maxT_le (le_congr ha (.eqRefl _) (le_maxT_l a b))
      (le_congr hb (.eqRefl _) (le_maxT_r a b)))

private theorem congrWidth_ug {X X' Y Y' M M' : PTm n}
    (hX : Γ ⊢[PRAAx] X ≐ X') (hY : Γ ⊢[PRAAx] Y ≐ Y') (hM : Γ ⊢[PRAAx] M ≐ M') :
    Γ ⊢[PRAAx] width X Y M ≐ width X' Y' M' := by
  unfold width
  exact congrMonus (congrAp2 quoF (congrMul hX hY) (congrMaxT_ug hX hM)) hX

private theorem two_le_geom_exp_ug {E₀ R k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] le two (E₀ * pw R k) :=
  le_congr (Common.mul_one_right two) (.eqRefl _)
    (Common.mul_le_mul hE₀ (pw_one_le (le_trans one_le_two_ug hR) k))

/-- `2 ≤ autoGeomRatio A₀ A₁ B₀ B₁` whenever `1 ≤ A₀, A₁, B₀, B₁`. -/
theorem autoGeomRatio_ge_two {A₀ A₁ B₀ B₁ : PTm n}
    (hA₀ : Γ ⊢[PRAAx] le one A₀) (hA₁ : Γ ⊢[PRAAx] le one A₁)
    (hB₀ : Γ ⊢[PRAAx] le one B₀) (hB₁ : Γ ⊢[PRAAx] le one B₁) :
    Γ ⊢[PRAAx] le two (autoGeomRatio A₀ A₁ B₀ B₁) := by
  unfold autoGeomRatio
  exact le_congr (Common.mul_one_right two) (.eqRefl _)
    (mul_le_mul_left two (one_le_err_prod hA₀ hA₁ hB₀ hB₁))

/-- Exact doubling identity for `autoGeomRatio`:
`2 · (A₁² · B₀² · A₀ · B₁ · E_k) = E_{k+1}`. -/
theorem autoGeom_hdoub_eq (E₀ A₀ A₁ B₀ B₁ X Y k : PTm n) :
    Γ ⊢[PRAAx]
      two * (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ *
        inst2 geomShellExp k (pairT (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁)) (pairT X Y))) ≐
      inst2 geomShellExp (succ k) (pairT (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁)) (pairT X Y)) := by
  let R := autoGeomRatio A₀ A₁ B₀ B₁
  have h1 := congrMul (Γ := Γ) (.eqRefl two)
    (congrMul (.eqRefl (A₁ * A₁ * B₀ * B₀ * A₀ * B₁)) (geomShellExp_at k E₀ R X Y))
  have h2 : Γ ⊢[PRAAx]
      two * (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * (E₀ * pw R k)) ≐ E₀ * (pw R k * R) := by
    unfold R autoGeomRatio; ipra_ring
  exact h1.eqTrans (h2.eqTrans
    ((congrMul (.eqRefl E₀) (pw_succ R k).eqSymm).eqTrans
      (geomShellExp_at (succ k) E₀ R X Y).eqSymm))

-- ============================================================================
-- Section 2: Single-shell and sub-cutoff lower bounds on `geomShellGainSum`
-- ============================================================================

/-- `2 · X_k + 2 = 2^{E₀ · R^k}` for `E₀ ≥ 2, R ≥ 2`. -/
theorem two_mul_geomShellHalf_add_two {E₀ R X Y k : PTm n}
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] two * inst2 geomShellHalf k (pairT (pairT E₀ R) (pairT X Y)) + two ≐
      pw two (E₀ * pw R k) := by
  have hpos_half : Γ ⊢[PRAAx] le one (pw two (pred (E₀ * pw R k))) :=
    pw_one_le one_le_two_ug (pred (E₀ * pw R k))
  have hX_eq : Γ ⊢[PRAAx] monus (pw two (pred (E₀ * pw R k))) one + one ≐
      pw two (pred (E₀ * pw R k)) :=
    (add_comm _ one).eqTrans (eq_add_of_le hpos_half).eqSymm
  have h1 : Γ ⊢[PRAAx] two * monus (pw two (pred (E₀ * pw R k))) one + two ≐
      two * pw two (pred (E₀ * pw R k)) := by
    have hdist : Γ ⊢[PRAAx] two * (monus (pw two (pred (E₀ * pw R k))) one + one) ≐
        two * monus (pw two (pred (E₀ * pw R k))) one + two :=
      (mul_add two _ one).eqTrans (congrAdd (.eqRefl _) (Common.mul_one_right two))
    exact hdist.eqSymm.eqTrans (congrMul (.eqRefl two) hX_eq)
  have hpred : Γ ⊢[PRAAx] E₀ * pw R k ≐ succ (pred (E₀ * pw R k)) :=
    Common.pos_of_one_le (le_trans one_le_two_ug (two_le_geom_exp_ug hE₀ hR))
  have h2 : Γ ⊢[PRAAx] two * pw two (pred (E₀ * pw R k)) ≐ pw two (E₀ * pw R k) :=
    (mul_comm two (pw two (pred (E₀ * pw R k)))).eqTrans
      ((pw_succ two (pred (E₀ * pw R k))).eqSymm.eqTrans
        (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hpred.eqSymm))
  exact (congrAdd (congrMul (.eqRefl two) (geomShellHalf_at k E₀ R X Y)) (.eqRefl two)).eqTrans
    (h1.eqTrans h2)

private theorem inst2_le_sumF_add (F : PTm 2) (k d z : PTm n) :
    Γ ⊢[PRAAx] le (inst2 F k z) (ap2 (sumF F) (succ k + d) z) := by
  ipra_induct d using [subst_le, subst_ap2, subst_inst2, PTm.subst_add, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  · exact le_congr (.eqRefl _)
      ((congrAp2 (sumF F) (add_zero (succ k)) (.eqRefl z)).eqTrans
        (sum_succ' F k z)).eqSymm
      (le_add_left (inst2 F k z) (ap2 (sumF F) k z))
  · ipra_step [ih] using [subst_le, subst_ap2, subst_inst2, PTm.subst_add, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    ipra_scope j _ Δ shifting [k, z]
    exact le_trans ih
      (le_congr (.eqRefl _)
        ((congrAp2 (sumF F) (add_succ (succ k') j) (.eqRefl z')).eqTrans
          (sum_succ' F (succ k' + j) z')).eqSymm
        (le_add_right _ _))

/-- Any single term `F(k, z)` with `k < S` is bounded by `∑_{j < S} F(j, z)`. -/
theorem inst2_le_sumF_of_lt (F : PTm 2) {k S z : PTm n} (hk : Γ ⊢[PRAAx] lt k S) :
    Γ ⊢[PRAAx] le (inst2 F k z) (ap2 (sumF F) S z) :=
  le_congr (.eqRefl _)
    (congrAp2 (sumF F) (eq_add_of_le hk).eqSymm (.eqRefl z))
    (inst2_le_sumF_add F k (monus S (succ k)) z)

/-- Single-shell lower bound on `geomShellGainSum`: for `k < S`,
`X_k · (E₀ · R^k) · width X Y (2^{E₀ · R^{k+1}}) ≤ geomShellGainSum`. -/
theorem geomShellGainSum_single_shell_lower {E₀ R X Y S k : PTm n}
    (hk : Γ ⊢[PRAAx] lt k S) :
    Γ ⊢[PRAAx]
      le (inst2 geomShellHalf k (pairT (pairT E₀ R) (pairT X Y)) *
            (E₀ * pw R k) * width X Y (pw two (E₀ * pw R (succ k))))
         (ap2 (sumF geomShellGain) S (pairT (pairT E₀ R) (pairT X Y))) :=
  le_trans
    (le_congr
      ((geomShellGain_at k E₀ R X Y).eqTrans
        (congrMul (congrMul (.eqRefl _) (geomShellExp_at k E₀ R X Y))
          (congrWidth_ug (.eqRefl X) (.eqRefl Y) (geomShellCap_at k E₀ R X Y))))
      (.eqRefl _)
      (le_refl _))
    (inst2_le_sumF_of_lt geomShellGain hk)

/-- Closed-form sub-cutoff single-shell lower bound on `geomShellGainSum`:
for `1 ≤ X`, `2 ≤ E₀`, `2 ≤ R`, `2^{E₀ · R^S} ≤ X`, and `k < S`,
`(E₀ · R^k) · (Y ∸ X) · 2^{E₀ · R^k} ≤ 2 · sumGain + 2 · (E₀ · R^k) · (Y ∸ X)`. -/
theorem two_mul_geomShellGainSum_subcutoff_shell_lower {E₀ R X Y S k : PTm n}
    (hx : Γ ⊢[PRAAx] le one X)
    (hE₀ : Γ ⊢[PRAAx] le two E₀) (hR : Γ ⊢[PRAAx] le two R)
    (hSX : Γ ⊢[PRAAx] le (pw two (E₀ * pw R S)) X)
    (hk : Γ ⊢[PRAAx] lt k S) :
    Γ ⊢[PRAAx]
      le ((E₀ * pw R k) * monus Y X * pw two (E₀ * pw R k))
         (two * ap2 (sumF geomShellGain) S (pairT (pairT E₀ R) (pairT X Y)) +
           two * (E₀ * pw R k) * monus Y X) := by
  let z_g := pairT (pairT E₀ R) (pairT X Y)
  let Ek := E₀ * pw R k
  let Xk := inst2 geomShellHalf k z_g
  have hM_le : Γ ⊢[PRAAx] le (pw two (E₀ * pw R (succ k))) X :=
    le_trans (pw_le_pw_exp one_le_two_ug
      (mul_le_mul_left E₀ (pw_le_pw_exp (le_trans one_le_two_ug hR) hk))) hSX
  have hW : Γ ⊢[PRAAx] width X Y (pw two (E₀ * pw R (succ k))) ≐ monus Y X :=
    width_eq_sub_of_le hx hM_le
  have hsingle := le_congr (congrMul (.eqRefl (Xk * Ek)) hW) (.eqRefl _)
    (geomShellGainSum_single_shell_lower hk)
  have h2 := add_le_add_right (two * Ek * monus Y X) (mul_le_mul_left two hsingle)
  have hL : Γ ⊢[PRAAx]
      two * (Xk * Ek * monus Y X) + two * Ek * monus Y X ≐ Ek * monus Y X * pw two Ek :=
    (show Γ ⊢[PRAAx]
        two * (Xk * Ek * monus Y X) + two * Ek * monus Y X ≐
        Ek * monus Y X * (two * Xk + two) by ipra_ring).eqTrans
      (congrMul (.eqRefl (Ek * monus Y X)) (two_mul_geomShellHalf_add_two hE₀ hR))
  exact le_congr hL (.eqRefl _) h2

-- ============================================================================
-- Section 3: Zero-`hdoub` uniform-constant geometric-shell bounds
-- ============================================================================

/-- **Zero-`hdoub` uniform-constant geometric-shell bound into `remaining`**:
given fixed constants `A₀, A₁, B₀, B₁ ≥ 1` (independent of `k`) and
complementary Mertens bounds along `u(k) = 2^{E₀ · R^k} ∸ 2` with
`R = autoGeomRatio A₀ A₁ B₀ B₁`, yields
`2^{geomShellGainSum X Y E₀ R S} ≤ remaining B X Y X w`. -/
theorem geomShell_uniform_mertens_le_remaining {D : PRAModel} {x : D.V}
    (H Sel G B : PTm 2) {X Y E₀ S A₀ A₁ B₀ B₁ z w m : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x) (hA₁ : le one A₁ ∈ theory D x)
    (hB₀ : le one B₀ ∈ theory D x) (hB₁ : le one B₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) S)) (succ Y) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m)
         (A₁ * pw (weight natEulerTable H
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m) ∈ theory D x)
    (up_H : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable H
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m)
         (B₀ * (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m) ∈ theory D x)
    (up_S : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m))
         (B₁ * (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m))
         (A₀ * pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
      selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ (autoGeomRatio A₀ A₁ B₀ B₁) S))
      (remaining B X Y X w) ∈ theory D x := by
  let R := autoGeomRatio A₀ A₁ B₀ B₁
  have hR : le two R ∈ theory D x := by
    ipra_derive [hA₀, hA₁, hB₀, hB₁]
    exact autoGeomRatio_ge_two hA₀ hA₁ hB₀ hB₁
  refine geomShell_doubling_le_remaining_exact G B hx hE₀ hR hSY ?_ hB_pos hB_sel
  intro k hk
  have hk_le : le k S ∈ theory D x := by ipra_derive [hk]; exact le_trans (le_succ_self k) hk
  have hsk_le : le (succ k) S ∈ theory D x := hk
  have hcut : le (inst2 geomEulerSchedule k (pairT E₀ R))
      (inst2 geomEulerSchedule (succ k) (pairT E₀ R)) ∈ theory D x := by
    ipra_derive [hE₀, hR]; exact geomEulerSchedule_mono hE₀ hR
  have hX₀ : le one (inst2 geomShellHalf k (pairT (pairT E₀ R) (pairT X Y))) ∈ theory D x := by
    ipra_derive [hE₀, hR]; exact geomShellHalf_pos hE₀ hR
  have h_large : le (two * inst2 geomShellHalf k (pairT (pairT E₀ R) (pairT X Y)))
      (succ (inst2 geomEulerSchedule k (pairT E₀ R))) ∈ theory D x := by
    ipra_derive [hE₀, hR]; exact geomShell_large_base hE₀ hR
  have h_dyadic : le (pw two (inst2 geomShellExp k (pairT (pairT E₀ R) (pairT X Y))))
      (two + inst2 geomEulerSchedule k (pairT E₀ R)) ∈ theory D x := by
    ipra_derive [hE₀, hR]; exact geomShell_dyadic_floor hE₀ hR
  have hL₀_pos : le one (E₀ * pw R k) ∈ theory D x := by
    ipra_derive [hE₀, hR]; exact le_trans one_le_two_ug (two_le_geom_exp_ug hE₀ hR)
  have hL₁_pos : le one (E₀ * pw R (succ k)) ∈ theory D x := by
    ipra_derive [hE₀, hR]; exact le_trans one_le_two_ug (two_le_geom_exp_ug hE₀ hR)
  have hC_pos : le one (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * (E₀ * pw R k)) ∈ theory D x := by
    ipra_derive [hA₀, hA₁, hB₀, hB₁, hL₀_pos]
    exact one_le_mul_ug (one_le_err_prod hA₀ hA₁ hB₀ hB₁) hL₀_pos
  have hdoub : le (two * (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * (E₀ * pw R k)))
      (E₀ * pw R (succ k)) ∈ theory D x := by
    ipra_derive []
    exact le_congr
      (congrMul (.eqRefl two) (congrMul (.eqRefl _) (geomShellExp_at k E₀ R X Y)))
      (geomShellExp_at (succ k) E₀ R X Y)
      (le_congr (.eqRefl _) (autoGeom_hdoub_eq E₀ A₀ A₁ B₀ B₁ X Y k) (le_refl _))
  exact complementary_window_doubling_product_lower natEulerTable hcut hX₀ hL₀_pos hL₁_pos
    hC_pos hdoub
    (fun i _ hge => by ipra_derive [h_large, hge]; exact large_base_natEuler_of_le h_large hge)
    (fun i _ hge => by ipra_derive [h_dyadic, hge]; exact dyadic_floor_natEuler_of_le h_dyadic hge)
    (cover k hk) (low_H (succ k) hsk_le) (up_H k hk_le) (up_S (succ k) hsk_le) (low_S k hk_le)

/-- Layer-product form of `geomShell_uniform_mertens_le_remaining`. -/
theorem geomShell_uniform_mertens_le_layers {D : PRAModel} {x : D.V}
    (H Sel G B : PTm 2) {X Y E₀ S A₀ A₁ B₀ B₁ z w m : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x) (hA₁ : le one A₁ ∈ theory D x)
    (hB₀ : le one B₀ ∈ theory D x) (hB₁ : le one B₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) S)) (succ Y) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m)
         (A₁ * pw (weight natEulerTable H
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m) ∈ theory D x)
    (up_H : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable H
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m)
         (B₀ * (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m) ∈ theory D x)
    (up_S : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m))
         (B₁ * (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m))
         (A₀ * pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
      selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ (autoGeomRatio A₀ A₁ B₀ B₁) S))
      (ap2 (prodF (layer B)) (monus Y X) (layerInput X Y w)) ∈ theory D x := by
  have hrem := geomShell_uniform_mertens_le_remaining
    H Sel G B hx hE₀ hA₀ hA₁ hB₀ hB₁ hSY cover low_H up_H up_S low_S hB_pos hB_sel
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (product_layers B X Y w hx hxy) hrem

/-- Projection of `geomShell_uniform_mertens_le_remaining` into
`projectedProduct w_prog primeOnlyProfile X Y z_w`. -/
theorem geomShell_uniform_mertens_le_projected_prime {D : PRAModel} {x : D.V}
    (w_prog H Sel G : PTm 2) {X Y E₀ S A₀ A₁ B₀ B₁ z z_w m : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x) (hA₁ : le one A₁ ∈ theory D x)
    (hB₀ : le one B₀ ∈ theory D x) (hB₁ : le one B₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) S)) (succ Y) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m)
         (A₁ * pw (weight natEulerTable H
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m) ∈ theory D x)
    (up_H : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable H
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m)
         (B₀ * (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m) ∈ theory D x)
    (up_S : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m))
         (B₁ * (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m))
         (A₀ * pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m)) ∈ theory D x)
    (h_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
      selected D x G i z → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
      selected D x G i z → le (two * m) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ (autoGeomRatio A₀ A₁ B₀ B₁) S))
      (projectedProduct w_prog primeOnlyProfile X Y z_w) ∈ theory D x := by
  have hl := geomShell_uniform_mertens_le_layers
    H Sel G (weightedPrimeBase w_prog) hx hxy hE₀ hA₀ hA₁ hB₀ hB₁ hSY
    cover low_H up_H up_S low_S
    (fun j _ => of_derivation .nil (weightedPrimeBase_pos w_prog j z_w))
    (fun i hi hsel => by
      have hp := h_prime i hi hsel
      have hw := h_weight i hi hsel
      ipra_derive [hp, hw]
      exact weightedPrimeBase_sel_lower w_prog hp hw)
  ipra_derive [hl, hx, hxy]
  exact le_congr (.eqRefl _) (weighted_prime_product_layers w_prog X Y z_w hx hxy).eqSymm hl

/-- Projection of `geomShell_uniform_mertens_le_remaining` into
`projectedProduct w_prog windowProfile X Y z_w`. -/
theorem geomShell_uniform_mertens_le_projected_window {D : PRAModel} {x : D.V}
    (w_prog H Sel G : PTm 2) {X Y E₀ S A₀ A₁ B₀ B₁ z z_w m : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x) (hA₁ : le one A₁ ∈ theory D x)
    (hB₀ : le one B₀ ∈ theory D x) (hB₁ : le one B₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) S)) (succ Y) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m)
         (A₁ * pw (weight natEulerTable H
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m) ∈ theory D x)
    (up_H : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable H
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m)
         (B₀ * (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m) ∈ theory D x)
    (up_S : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m))
         (B₁ * (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m))
         (A₀ * pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m)) ∈ theory D x)
    (h_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
      selected D x G i z → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
      selected D x G i z → le (two * m) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ (autoGeomRatio A₀ A₁ B₀ B₁) S))
      (projectedProduct w_prog windowProfile X Y z_w) ∈ theory D x := by
  have hp := geomShell_uniform_mertens_le_projected_prime
    w_prog H Sel G hx hxy hE₀ hA₀ hA₁ hB₀ hB₁ hSY cover low_H up_H up_S low_S h_prime h_weight
  ipra_derive [hp]
  exact le_trans hp (weighted_prime_le_window w_prog X Y z_w)

/-- Direct derivation of `ReciprocalWindow.weightedProductBound` from
zero-`hdoub` uniform-constant geometric-shell Mertens bounds. -/
theorem weightedProductBound_of_geomShell_uniform_mertens {D : PRAModel} {x : D.V}
    (w_prog H Sel G : PTm 2) {X Y E₀ S A₀ A₁ B₀ B₁ z z_w m a m_rank : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x) (hA₁ : le one A₁ ∈ theory D x)
    (hB₀ : le one B₀ ∈ theory D x) (hB₁ : le one B₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) S)) (succ Y) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m)
         (A₁ * pw (weight natEulerTable H
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m) ∈ theory D x)
    (up_H : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable H
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m)
         (B₀ * (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) m) ∈ theory D x)
    (up_S : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m))
         (B₁ * (E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ B₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m))
         (A₀ * pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) z) (two * m)) ∈ theory D x)
    (h_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
      selected D x G i z → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoGeomRatio A₀ A₁ B₀ B₁))) ∈ theory D x →
      selected D x G i z → le (two * m) (inst2 w_prog (succ i) z_w) ∈ theory D x)
    (hcov : le (pw Y (X * Y))
      (pw X (X * Y) *
        pw two (geomShellGainSum X Y E₀ (autoGeomRatio A₀ A₁ B₀ B₁) S +
          allowance m_rank Y a)) ∈ theory D x) :
    weightedProductBound w_prog X Y z_w a m_rank ∈ theory D x := by
  have hl := geomShell_uniform_mertens_le_layers
    H Sel G (weightedPrimeBase w_prog) hx hxy hE₀ hA₀ hA₁ hB₀ hB₁ hSY
    cover low_H up_H up_S low_S
    (fun j _ => of_derivation .nil (weightedPrimeBase_pos w_prog j z_w))
    (fun i hi hsel => by
      have hp := h_prime i hi hsel
      have hw := h_weight i hi hsel
      ipra_derive [hp, hw]
      exact weightedPrimeBase_sel_lower w_prog hp hw)
  ipra_derive [hl, hx, hxy, hcov]
  exact weightedProductBound_of_gain_le w_prog hx hxy hl hcov

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
