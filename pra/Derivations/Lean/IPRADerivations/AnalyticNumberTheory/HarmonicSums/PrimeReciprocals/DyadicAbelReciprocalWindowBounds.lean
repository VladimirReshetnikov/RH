import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.WeightedWindowScheduleCriteria
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.AbelSchedulePrimeProductBounds

/-! # Dyadic Abel reciprocal-window bounds (`hdoub`-free)

Instantiates the global `hdoub`-free Abel schedule bounds of
`AbelSchedulePrimeProductBounds` on the unit-stride dyadic schedule
`two + u(k) = 2^{E₀ + k}` (`dyadicEulerSchedule`), combining:

1. **Uniform per-shell `X_k · width X Y M_k` lower bounds** in both the
   in-window regime (`X ≤ 2^{E₀ + 1}`, `2^{E₀ + S} ≤ Y`) and the sub-cutoff
   regime (`2^{E₀ + S} ≤ X`).
2. **Node-level `denominator`-canceling ratio lemmas** and prefix-product
   accumulation for `abelShiftedPrefixPow`.
3. **Telescoping shifted linear products** handling additive Mertens slack
   `K₀` with polynomial cost `(K₀ + 1)^{E₀} · (E₀ + S + K₀)^{K₀}` against the
   exponential gain `2^S`.
4. **End-to-end `hdoub`-free bounds into `remaining` and `projectedProduct`**.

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
  (width column layer layerInput remaining product_layers
   projectedProduct primeOnlyProfile weightedPrimeBase weighted_prime_product_layers)
open WeightedSelection (base denominator weight selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_two_da : Γ ⊢[PRAAx] le one two := le_succ_self one

private theorem one_le_four_da : Γ ⊢[PRAAx] le one (two * two) :=
  le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul one_le_two_da one_le_two_da)

private theorem one_le_add_of_left {a : PTm n} (b : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (a + b) :=
  le_trans ha (le_add_right a b)

private theorem two_mul_eq_add_self (m : PTm n) : Γ ⊢[PRAAx] two * m ≐ m + m := by ipra_ring

private theorem factor_one_le_da (U G : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 (WeightedSelection.factor U G) i z) := by
  simp only [WeightedSelection.factor, WeightedSelection.base, inst2, PTm.subst_add,
    ConciseIPRA.PTm.subst_succ]
  exact le_trans (Common.one_le_succ _) (le_add_right _ _)

private theorem weight_pos_da {D : PRAModel} {x : D.V} (U G : PTm 2) (N z : PTm 1) :
    le one (weight U G N z) ∈ theory D x :=
  of_derivation .nil (by
    unfold weight
    refine prod_one_le_bounded (WeightedSelection.factor U G) z N ?_
    ipra_enter [_hi]
    exact factor_one_le_da U G (var 0) (Syn.shift z))

private theorem abelShiftedPrefixPow_weight_pos (F u : PTm 2) (E₀ S z_u z : PTm n) :
    Γ ⊢[PRAAx]
      le one (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable F u)))
        S (pairT (pairT E₀ one) (pairT z_u z))) := by
  let pref := abelShiftedPrefixPow (schedulePrefixWeight natEulerTable F u)
  ipra_induct S using [subst_le, subst_ap2, subst_pairT, one]
  · exact le_congr (.eqRefl one) (prod_zero pref _).eqSymm (le_refl one)
  · ipra_step [ih] using [subst_le, subst_ap2, subst_pairT, one]
    ipra_scope k _ Δ shifting [E₀, z_u, z]
    let P' := pairT (pairT E₀' one) (pairT z_u' z')
    have hstep : Δ ⊢[PRAAx] le one (inst2 pref k P') :=
      le_congr (.eqRefl one)
        ((abelShiftedPrefixPow_at (schedulePrefixWeight natEulerTable F u) k E₀' one
            (pairT z_u' z')).eqTrans
          ((pw_one _).eqTrans (schedulePrefixWeight_at natEulerTable F u (succ k) z_u' z'))).eqSymm
        (prod_one_le_bounded (WeightedSelection.factor natEulerTable F) z'
          (inst2 u (succ k) z_u') (by
            ipra_enter [_hi]
            exact factor_one_le_da natEulerTable F (var 0) (Syn.shift z')))
    exact le_congr (one_mul one) (prod_succ' pref k P').eqSymm
      (Common.mul_le_mul ih hstep)

private theorem mul_rearr_combine (a b c d : PTm n) :
    Γ ⊢[PRAAx] b * ((a * c) * d) ≐ a * ((b * c) * d) := by ipra_ring

private theorem exp_unit_stride_eq (E₀ S KT : PTm n) :
    Γ ⊢[PRAAx] (E₀ + one * S) * KT ≐ (E₀ + S) * KT :=
  congrMul (congrAdd (.eqRefl E₀) (one_mul S)) (.eqRefl KT)

private theorem unit_const_pow_mul_eq (e A R : PTm n) :
    Γ ⊢[PRAAx] pw (one * one * one * (one * one * one)) e * A * R ≐ A * R := by
  have hone : Γ ⊢[PRAAx] pw (one * one * one * (one * one * one)) e ≐ one :=
    (Combinatorics.BinomialTheorem.congrPw (by ipra_ring) (.eqRefl e)).eqTrans (pw_base_one e)
  exact (congrMul (congrMul hone (.eqRefl A)) (.eqRefl R)).eqTrans
    (congrMul (one_mul A) (.eqRefl R))

private theorem prod_scaledLinearShiftSeq_pos {c E : PTm n} (S : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le one (ap2 (prodF scaledLinearShiftSeq) S (pairT c E)) := by
  have hlin : Γ ⊢[PRAAx] le (pw E S) (ap2 (prodF linearShiftSeq) S E) := by
    ipra_induct S using [pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    · exact le_congr (pw_zero E).eqSymm (prod_zero linearShiftSeq E).eqSymm (le_refl one)
    · ipra_step [ih] using [pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero]
      ipra_scope j _ Δ shifting [E]
      exact le_congr (pw_succ E' j).eqSymm
        ((prod_succ' linearShiftSeq j E').eqTrans
          (congrMul (.eqRefl _) (linearShiftSeq_at j E'))).eqSymm
        (Common.mul_le_mul ih (le_add_right E' (succ j)))
  have h1 : Γ ⊢[PRAAx] le (pw (c * E) S) (ap2 (prodF scaledLinearShiftSeq) S (pairT c E)) :=
    le_congr (pw_mul_bases c E S).eqSymm (prod_scaledLinearShiftSeq_eq c E S).eqSymm
      (mul_le_mul_left (pw c S) hlin)
  have hcE : Γ ⊢[PRAAx] le one (c * E) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hc hE)
  exact le_trans (pw_one_le hcE S) h1

-- ============================================================================
-- Section 1: Uniform per-shell `X_k · width X Y M_k` lower bounds
-- ============================================================================

/-- In-window uniform lower bound on `X_k · width X Y M_k` for `k < S`:
if `1 ≤ X`, `2 ≤ E₀`, `X ≤ 2^{E₀ + 1}`, `2^{E₀ + S} ≤ Y`, and
`4T + 2^{E₀ + S} · succ X + 4Y ≤ X · Y`, then `T ≤ X_k · width X Y M_k`. -/
theorem dyadicShell_inwindow_uniform_half_mul_width_lower {E₀ X Y S T k : PTm n}
    (hx : Γ ⊢[PRAAx] le one X)
    (hE₀ : Γ ⊢[PRAAx] le two E₀)
    (hX0 : Γ ⊢[PRAAx] le X (pw two (succ E₀)))
    (hSY : Γ ⊢[PRAAx] le (pw two (E₀ + S)) Y)
    (hT_fit : Γ ⊢[PRAAx] le ((two * two) * T + pw two (E₀ + S) * succ X + (two * two) * Y) (X * Y))
    (hk : Γ ⊢[PRAAx] lt k S) :
    Γ ⊢[PRAAx] le T
      (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
        width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) := by
  let z_g := pairT E₀ (pairT X Y)
  let M := inst2 dyadicShellCap k z_g
  let Xk := inst2 dyadicShellHalf k z_g
  let W := width X Y M
  have hE01_le : Γ ⊢[PRAAx] le (succ E₀) (E₀ + succ k) :=
    le_congr ((add_succ E₀ zero).eqTrans (congrSucc (add_zero E₀))) (.eqRefl _)
      (add_le_add_left E₀ (Common.one_le_succ k))
  have hXM : Γ ⊢[PRAAx] le X M :=
    le_congr (.eqRefl X) (dyadicShellCap_at k E₀ X Y).eqSymm
      (le_trans hX0 (pw_le_pw_exp one_le_two_da hE01_le))
  have hM_le_S : Γ ⊢[PRAAx] le M (pw two (E₀ + S)) :=
    le_congr (dyadicShellCap_at k E₀ X Y).eqSymm (.eqRefl _)
      (pw_le_pw_exp one_le_two_da (add_le_add_left E₀ hk))
  have hMY : Γ ⊢[PRAAx] le M Y := le_trans hM_le_S hSY
  have hbase := four_mul_dyadicShellHalf_mul_width_lower hx hE₀ hXM hMY
  have hup := le_trans hbase
    (add_le_add_right ((two * two) * Y)
      (add_le_add_left ((two * two) * Xk * W) (mul_le_mul_right (succ X) hM_le_S)))
  have hchain := le_trans hT_fit hup
  have hrearr : Γ ⊢[PRAAx]
      ((two * two) * T + (pw two (E₀ + S) * succ X + (two * two) * Y)) ≐
      ((two * two) * T + pw two (E₀ + S) * succ X + (two * two) * Y) :=
    (add_assoc _ _ _).eqSymm
  have hrearr2 : Γ ⊢[PRAAx]
      ((two * two) * Xk * W + (pw two (E₀ + S) * succ X + (two * two) * Y)) ≐
      ((two * two) * Xk * W + pw two (E₀ + S) * succ X + (two * two) * Y) :=
    (add_assoc _ _ _).eqSymm
  have hcancel := le_of_add_le_add_right (le_congr hrearr.eqSymm hrearr2.eqSymm hchain)
  exact Common.mul_cancel_le one_le_four_da
    (le_congr (.eqRefl _) (mul_assoc (two * two) Xk W) hcancel)

/-- Sub-cutoff uniform lower bound on `X_k · width X Y M_k` for `k < S`:
if `1 ≤ X`, `2 ≤ E₀`, and `2^{E₀ + S} ≤ X`, then
`X_0 · (Y ∸ X) ≤ X_k · width X Y M_k`. -/
theorem dyadicShell_subcutoff_uniform_half_mul_width_lower {E₀ X Y S k : PTm n}
    (hx : Γ ⊢[PRAAx] le one X)
    (hE₀ : Γ ⊢[PRAAx] le two E₀)
    (hSX : Γ ⊢[PRAAx] le (pw two (E₀ + S)) X)
    (hk : Γ ⊢[PRAAx] lt k S) :
    Γ ⊢[PRAAx] le
      (inst2 dyadicShellHalf zero (pairT E₀ (pairT X Y)) * monus Y X)
      (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
        width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) := by
  let z_g := pairT E₀ (pairT X Y)
  have hMX : Γ ⊢[PRAAx] le (inst2 dyadicShellCap k z_g) X :=
    le_congr (dyadicShellCap_at k E₀ X Y).eqSymm (.eqRefl X)
      (le_trans (pw_le_pw_exp one_le_two_da (add_le_add_left E₀ hk)) hSX)
  have hW : Γ ⊢[PRAAx] width X Y (inst2 dyadicShellCap k z_g) ≐ monus Y X :=
    width_eq_sub_of_le hx hMX
  have hE0_le : Γ ⊢[PRAAx] le (pred (E₀ + zero)) (pred (E₀ + k)) := by
    have h1 : Γ ⊢[PRAAx] le (E₀ + zero) (E₀ + k) :=
      le_congr (add_zero E₀).eqSymm (.eqRefl _) (le_add_right E₀ k)
    have hp0 : Γ ⊢[PRAAx] E₀ + zero ≐ succ (pred (E₀ + zero)) :=
      Common.pos_of_one_le (le_trans (le_trans one_le_two_da hE₀) (le_add_right E₀ zero))
    have hpk : Γ ⊢[PRAAx] E₀ + k ≐ succ (pred (E₀ + k)) :=
      Common.pos_of_one_le (le_trans (le_trans one_le_two_da hE₀) (le_add_right E₀ k))
    have hadd : Γ ⊢[PRAAx] le (pred (E₀ + zero) + one) (pred (E₀ + k) + one) :=
      le_congr (hp0.eqTrans (succ_eq_add_one _)) (hpk.eqTrans (succ_eq_add_one _)) h1
    exact le_of_add_le_add_right hadd
  have hpow : Γ ⊢[PRAAx] le (pw two (pred (E₀ + zero))) (pw two (pred (E₀ + k))) :=
    pw_le_pw_exp one_le_two_da hE0_le
  have hpos0 : Γ ⊢[PRAAx] le one (pw two (pred (E₀ + zero))) :=
    pw_one_le one_le_two_da (pred (E₀ + zero))
  have hposk : Γ ⊢[PRAAx] le one (pw two (pred (E₀ + k))) :=
    pw_one_le one_le_two_da (pred (E₀ + k))
  have hX0_k : Γ ⊢[PRAAx] le (inst2 dyadicShellHalf zero z_g) (inst2 dyadicShellHalf k z_g) := by
    have hadd : Γ ⊢[PRAAx]
        le (monus (pw two (pred (E₀ + zero))) one + one)
           (monus (pw two (pred (E₀ + k))) one + one) :=
      le_congr ((eq_add_of_le hpos0).eqTrans (add_comm one _))
        ((eq_add_of_le hposk).eqTrans (add_comm one _)) hpow
    exact le_congr (dyadicShellHalf_at zero E₀ X Y).eqSymm (dyadicShellHalf_at k E₀ X Y).eqSymm
      (le_of_add_le_add_right hadd)
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) hW.eqSymm)
    (mul_le_mul_right (monus Y X) hX0_k)

-- ============================================================================
-- Section 2: Node-level `denominator`-canceling ratio lemmas
-- ============================================================================

/-- Cancel `denominator` at the top node `S`: from `L · d^m ≤ A₁ · wH^m` and
`wS^{2m} ≤ B₁ · L · d^{2m}`, deduce `L · wS^{2m} ≤ (A₁² B₁) · wH^{2m}`. -/
theorem complementary_top_ratio_lower {L d wH wS A₁ B₁ m : PTm n}
    (low_H : Γ ⊢[PRAAx] le (L * pw d m) (A₁ * pw wH m))
    (up_S : Γ ⊢[PRAAx] le (pw wS (two * m)) (B₁ * L * pw d (two * m))) :
    Γ ⊢[PRAAx] le (L * pw wS (two * m)) ((A₁ * A₁ * B₁) * pw wH (two * m)) := by
  have hsq : Γ ⊢[PRAAx] le (L * L * pw d (two * m)) (A₁ * A₁ * pw wH (two * m)) :=
    le_congr
      ((show Γ ⊢[PRAAx] (L * pw d m) * (L * pw d m) ≐ L * L * (pw d m * pw d m) by ipra_ring).eqTrans
        (congrMul (.eqRefl _) ((pw_add d m m).eqSymm.eqTrans
          (Combinatorics.BinomialTheorem.congrPw (.eqRefl d) (two_mul_eq_add_self m).eqSymm))))
      ((show Γ ⊢[PRAAx] (A₁ * pw wH m) * (A₁ * pw wH m) ≐ A₁ * A₁ * (pw wH m * pw wH m) by ipra_ring).eqTrans
        (congrMul (.eqRefl _) ((pw_add wH m m).eqSymm.eqTrans
          (Combinatorics.BinomialTheorem.congrPw (.eqRefl wH) (two_mul_eq_add_self m).eqSymm))))
      (Common.mul_le_mul low_H low_H)
  exact le_trans (mul_le_mul_left L up_S)
    (le_congr
      (show Γ ⊢[PRAAx] B₁ * (L * L * pw d (two * m)) ≐ L * (B₁ * L * pw d (two * m)) by ipra_ring)
      (show Γ ⊢[PRAAx] B₁ * (A₁ * A₁ * pw wH (two * m)) ≐ (A₁ * A₁ * B₁) * pw wH (two * m) by ipra_ring)
      (mul_le_mul_left B₁ hsq))

/-- Cancel `denominator` at an intermediate/bottom node: from
`wH^m ≤ B₀ · L · d^m` and `L · d^{2m} ≤ A₀ · wS^{2m}`, deduce
`wH^{2m} ≤ (B₀² · A₀ · L) · wS^{2m}`. -/
theorem complementary_node_ratio_upper {L d wH wS A₀ B₀ m : PTm n}
    (up_H : Γ ⊢[PRAAx] le (pw wH m) (B₀ * L * pw d m))
    (low_S : Γ ⊢[PRAAx] le (L * pw d (two * m)) (A₀ * pw wS (two * m))) :
    Γ ⊢[PRAAx] le (pw wH (two * m)) ((B₀ * B₀ * A₀ * L) * pw wS (two * m)) := by
  have hsq : Γ ⊢[PRAAx] le (pw wH (two * m)) ((B₀ * B₀ * L) * (L * pw d (two * m))) :=
    le_congr
      ((pw_add wH m m).eqSymm.eqTrans
        (Combinatorics.BinomialTheorem.congrPw (.eqRefl wH) (two_mul_eq_add_self m).eqSymm))
      ((show Γ ⊢[PRAAx] (B₀ * L * pw d m) * (B₀ * L * pw d m) ≐
          (B₀ * B₀ * L) * (L * (pw d m * pw d m)) by ipra_ring).eqTrans
        (congrMul (.eqRefl _) (congrMul (.eqRefl L)
          ((pw_add d m m).eqSymm.eqTrans
            (Combinatorics.BinomialTheorem.congrPw (.eqRefl d) (two_mul_eq_add_self m).eqSymm)))))
      (Common.mul_le_mul up_H up_H)
  exact le_trans hsq
    (le_congr (.eqRefl _)
      (show Γ ⊢[PRAAx] (B₀ * B₀ * L) * (A₀ * pw wS (two * m)) ≐
          (B₀ * B₀ * A₀ * L) * pw wS (two * m) by ipra_ring)
      (mul_le_mul_left (B₀ * B₀ * L) low_S))

private theorem prefW_unit_succ_pow_eq {Γ : List (Fm PTm 1)} (F u : PTm 2)
    (k E₀ z_u z K : PTm 1) :
    Γ ⊢[PRAAx]
      pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable F u))) (succ k)
            (pairT (pairT E₀ one) (pairT z_u z))) K ≐
      pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable F u))) k
            (pairT (pairT E₀ one) (pairT z_u z))) K *
        pw (weight natEulerTable F (inst2 u (succ k) z_u) z) K := by
  let P := pairT (pairT E₀ one) (pairT z_u z)
  let pref := abelShiftedPrefixPow (schedulePrefixWeight natEulerTable F u)
  have hS : Γ ⊢[PRAAx] inst2 pref k P ≐
      weight natEulerTable F (inst2 u (succ k) z_u) z :=
    (abelShiftedPrefixPow_at (schedulePrefixWeight natEulerTable F u) k E₀ one (pairT z_u z)).eqTrans
      ((pw_one _).eqTrans (schedulePrefixWeight_at natEulerTable F u (succ k) z_u z))
  exact (Combinatorics.BinomialTheorem.congrPw
      ((prod_succ' pref k P).eqTrans (congrMul (.eqRefl _) hS)) (.eqRefl K)).eqTrans
    (pw_mul_bases _ _ K)

private theorem pref_ratio_step_rhs {Γ : List (Fm PTm 1)} (Sel u L_seq : PTm 2)
    (k E₀ z_u z z_L C₀ K : PTm 1) :
    Γ ⊢[PRAAx]
      (pw C₀ k * ap2 (prodF L_seq) k z_L *
          pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel u))) k
                (pairT (pairT E₀ one) (pairT z_u z))) K) *
        ((C₀ * inst2 L_seq k z_L) *
          pw (weight natEulerTable Sel (inst2 u (succ k) z_u) z) K) ≐
      pw C₀ (succ k) * ap2 (prodF L_seq) (succ k) z_L *
        pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel u))) (succ k)
              (pairT (pairT E₀ one) (pairT z_u z))) K :=
  (show Γ ⊢[PRAAx]
      (pw C₀ k * ap2 (prodF L_seq) k z_L *
          pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel u))) k
                (pairT (pairT E₀ one) (pairT z_u z))) K) *
        ((C₀ * inst2 L_seq k z_L) *
          pw (weight natEulerTable Sel (inst2 u (succ k) z_u) z) K) ≐
      (pw C₀ k * C₀) * (ap2 (prodF L_seq) k z_L * inst2 L_seq k z_L) *
        (pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel u))) k
                (pairT (pairT E₀ one) (pairT z_u z))) K *
          pw (weight natEulerTable Sel (inst2 u (succ k) z_u) z) K) by ipra_ring).eqTrans
    (congrMul (congrMul (pw_succ C₀ k).eqSymm (prod_succ' L_seq k z_L).eqSymm)
      (prefW_unit_succ_pow_eq Sel u k E₀ z_u z K).eqSymm)

/-- Multiply node-level ratio upper bounds across all shifted prefix nodes `1, …, S`. -/
theorem abelShiftedPrefixPow_unit_ratio_upper {D : PRAModel} {x : D.V}
    (H Sel u L_seq : PTm 2) {E₀ S z_u z z_L C₀ m : PTm 1}
    (hnode : ∀ k, lt k S ∈ theory D x →
      le (pw (weight natEulerTable H (inst2 u (succ k) z_u) z) (two * m))
        ((C₀ * inst2 L_seq k z_L) *
          pw (weight natEulerTable Sel (inst2 u (succ k) z_u) z) (two * m)) ∈ theory D x) :
    le (pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable H u))) S
              (pairT (pairT E₀ one) (pairT z_u z))) (two * m))
      (pw C₀ S * ap2 (prodF L_seq) S z_L *
        pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel u))) S
              (pairT (pairT E₀ one) (pairT z_u z))) (two * m)) ∈ theory D x := by
  let P := pairT (pairT E₀ one) (pairT z_u z)
  let pH := abelShiftedPrefixPow (schedulePrefixWeight natEulerTable H u)
  let pS := abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel u)
  let ψ : Fm PTm 2 :=
    le (pw (ap2 (prodF pH) (var 0) (Syn.shift P)) (Syn.shift (two * m)))
      (pw (Syn.shift C₀) (var 0) * ap2 (prodF L_seq) (var 0) (Syn.shift z_L) *
        pw (ap2 (prodF pS) (var 0) (Syn.shift P)) (Syn.shift (two * m)))
  have hacc := term_induction_upto D x ψ trivial S
    (by
      simp only [ψ, subst_le, subst_ap2, PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var,
        Syn.inst_zero]
      ipra_derive []
      have hL : ([] : List (Fm PTm 1)) ⊢[PRAAx]
          pw (ap2 (prodF pH) zero P) (two * m) ≐ one :=
        (Combinatorics.BinomialTheorem.congrPw (prod_zero pH P) (.eqRefl _)).eqTrans
          (pw_base_one _)
      have hR : ([] : List (Fm PTm 1)) ⊢[PRAAx]
          pw C₀ zero * ap2 (prodF L_seq) zero z_L *
            pw (ap2 (prodF pS) zero P) (two * m) ≐ one :=
        (congrMul (congrMul (pw_zero C₀) (prod_zero L_seq z_L))
          ((Combinatorics.BinomialTheorem.congrPw (prod_zero pS P) (.eqRefl _)).eqTrans
            (pw_base_one _))).eqTrans (by ipra_ring)
      exact le_congr hL.eqSymm hR.eqSymm (le_refl one))
    (fun k hk ih => by
      simp only [ψ, subst_le, subst_ap2, PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var,
        Syn.inst_zero] at ih ⊢
      have hn := hnode k hk
      ipra_derive [ih, hn]
      exact le_congr (prefW_unit_succ_pow_eq H u k E₀ z_u z (two * m)).eqSymm
        (pref_ratio_step_rhs Sel u L_seq k E₀ z_u z z_L C₀ (two * m))
        (Common.mul_le_mul ih hn))
  simpa only [ψ, subst_le, subst_ap2, PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var,
    Syn.inst_zero, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hacc

-- ============================================================================
-- Section 3: Telescoping shifted linear products (additive Mertens slack `K₀`)
-- ============================================================================

/-- Upper bound `∏_{k < K} (E + k + 1) ≤ (E + K)^K`. -/
theorem prod_linearShiftSeq_le_pow (E K : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (prodF linearShiftSeq) K E) (pw (E + K) K) := by
  ipra_induct K using [pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  · exact le_congr (prod_zero linearShiftSeq E).eqSymm (pw_zero (E + zero)).eqSymm (le_refl one)
  · ipra_step [ih] using [pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    ipra_scope j _ Δ shifting [E]
    have hE_le : Δ ⊢[PRAAx] le (E' + j) (E' + succ j) :=
      le_congr (.eqRefl _) (add_succ E' j).eqSymm (le_succ_self (E' + j))
    have h1 := le_trans ih (pw_le_pw j hE_le)
    have h2 : Δ ⊢[PRAAx] le (E' + succ j) (E' + succ j) := le_refl _
    exact le_congr
      ((prod_succ' linearShiftSeq j E').eqTrans
        (congrMul (.eqRefl _) (linearShiftSeq_at j E'))).eqSymm
      (pw_succ (E' + succ j) j).eqSymm
      (Common.mul_le_mul h1 h2)

/-- Lower bound `E^K ≤ ∏_{k < K} (E + k + 1)`. -/
theorem pw_le_prod_linearShiftSeq (E K : PTm n) :
    Γ ⊢[PRAAx] le (pw E K) (ap2 (prodF linearShiftSeq) K E) := by
  ipra_induct K using [pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  · exact le_congr (pw_zero E).eqSymm (prod_zero linearShiftSeq E).eqSymm (le_refl one)
  · ipra_step [ih] using [pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    ipra_scope j _ Δ shifting [E]
    have hstep : Δ ⊢[PRAAx] le E' (E' + succ j) := le_add_right E' (succ j)
    exact le_congr (pw_succ E' j).eqSymm
      ((prod_succ' linearShiftSeq j E').eqTrans
        (congrMul (.eqRefl _) (linearShiftSeq_at j E'))).eqSymm
      (Common.mul_le_mul ih hstep)

private theorem linearShiftSeq_slide (A K₀ : PTm n) :
    Γ ⊢[PRAAx] succ A * ap2 (prodF linearShiftSeq) K₀ (succ A) ≐
      ap2 (prodF linearShiftSeq) K₀ A * (A + succ K₀) := by
  ipra_induct K₀ using [subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  · exact (congrMul (.eqRefl (succ A)) (prod_zero linearShiftSeq (succ A))).eqTrans
      ((Common.mul_one_right (succ A)).eqTrans
        ((succ_eq_add_one A).eqTrans
          ((one_mul (A + one)).eqSymm.eqTrans
            (congrMul (prod_zero linearShiftSeq A).eqSymm (.eqRefl (A + one))))))
  · ipra_step [ih] using [subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    ipra_scope j _ Δ shifting [A]
    have hshift : Δ ⊢[PRAAx] succ A' + succ j ≐ A' + succ (succ j) :=
      (succ_add A' (succ j)).eqTrans (add_succ A' (succ j)).eqSymm
    have hL : Δ ⊢[PRAAx]
        succ A' * ap2 (prodF linearShiftSeq) (succ j) (succ A') ≐
        (succ A' * ap2 (prodF linearShiftSeq) j (succ A')) * (A' + succ (succ j)) :=
      (congrMul (.eqRefl _) ((prod_succ' linearShiftSeq j (succ A')).eqTrans
        (congrMul (.eqRefl _) ((linearShiftSeq_at j (succ A')).eqTrans hshift)))).eqTrans
        (mul_assoc _ _ _).eqSymm
    have hR : Δ ⊢[PRAAx]
        (ap2 (prodF linearShiftSeq) j A' * (A' + succ j)) * (A' + succ (succ j)) ≐
        ap2 (prodF linearShiftSeq) (succ j) A' * (A' + succ (succ j)) :=
      congrMul ((prod_succ' linearShiftSeq j A').eqTrans
        (congrMul (.eqRefl _) (linearShiftSeq_at j A'))).eqSymm (.eqRefl _)
    exact hL.eqTrans ((congrMul ih (.eqRefl _)).eqTrans hR)

/-- Exact telescoping identity for shifted linear products:
`∏_{k < K₀} (E₀ + k + 1) · ∏_{k < S} (E₀ + K₀ + k + 1) =
 ∏_{k < S} (E₀ + k + 1) · ∏_{k < K₀} (E₀ + S + k + 1)`. -/
theorem prod_linearShiftSeq_shift_telescopes (E₀ S K₀ : PTm n) :
    Γ ⊢[PRAAx]
      ap2 (prodF linearShiftSeq) K₀ E₀ * ap2 (prodF linearShiftSeq) S (E₀ + K₀) ≐
      ap2 (prodF linearShiftSeq) S E₀ * ap2 (prodF linearShiftSeq) K₀ (E₀ + S) := by
  ipra_induct S using [subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  · exact (congrMul (.eqRefl _) (prod_zero linearShiftSeq (E₀ + K₀))).eqTrans
      ((Common.mul_one_right _).eqTrans
        ((congrMul (prod_zero linearShiftSeq E₀)
          (congrAp2 (prodF linearShiftSeq) (.eqRefl K₀) (add_zero E₀))).eqTrans
          (one_mul _)).eqSymm)
  · ipra_step [ih] using [subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    ipra_scope k _ Δ shifting [E₀, K₀]
    have hidx : Δ ⊢[PRAAx] E₀' + K₀' + succ k ≐ E₀' + k + succ K₀' :=
      (add_assoc E₀' K₀' (succ k)).eqTrans
        ((congrAdd (.eqRefl E₀')
          ((add_succ K₀' k).eqTrans ((congrSucc (add_comm K₀' k)).eqTrans
            (add_succ k K₀').eqSymm))).eqTrans
          (add_assoc E₀' k (succ K₀')).eqSymm)
    have hslide := (linearShiftSeq_slide (Γ := Δ) (E₀' + k) K₀').eqSymm
    have hsuccE : Δ ⊢[PRAAx] succ (E₀' + k) ≐ E₀' + succ k := (add_succ E₀' k).eqSymm
    have hL : Δ ⊢[PRAAx]
        ap2 (prodF linearShiftSeq) K₀' E₀' * ap2 (prodF linearShiftSeq) (succ k) (E₀' + K₀') ≐
        (ap2 (prodF linearShiftSeq) K₀' E₀' * ap2 (prodF linearShiftSeq) k (E₀' + K₀')) *
          (E₀' + k + succ K₀') :=
      (congrMul (.eqRefl _) ((prod_succ' linearShiftSeq k (E₀' + K₀')).eqTrans
        (congrMul (.eqRefl _) ((linearShiftSeq_at k (E₀' + K₀')).eqTrans hidx)))).eqTrans
        (mul_assoc _ _ _).eqSymm
    have hmid : Δ ⊢[PRAAx]
        (ap2 (prodF linearShiftSeq) k E₀' * ap2 (prodF linearShiftSeq) K₀' (E₀' + k)) *
          (E₀' + k + succ K₀') ≐
        ap2 (prodF linearShiftSeq) k E₀' *
          ((E₀' + succ k) * ap2 (prodF linearShiftSeq) K₀' (E₀' + succ k)) :=
      (mul_assoc _ _ _).eqTrans
        (congrMul (.eqRefl _) (hslide.eqTrans
          (congrMul hsuccE (congrAp2 (prodF linearShiftSeq) (.eqRefl K₀') hsuccE))))
    have hR : Δ ⊢[PRAAx]
        ap2 (prodF linearShiftSeq) k E₀' *
          ((E₀' + succ k) * ap2 (prodF linearShiftSeq) K₀' (E₀' + succ k)) ≐
        ap2 (prodF linearShiftSeq) (succ k) E₀' * ap2 (prodF linearShiftSeq) K₀' (E₀' + succ k) :=
      (mul_assoc _ _ _).eqSymm.eqTrans
        (congrMul ((prod_succ' linearShiftSeq k E₀').eqTrans
          (congrMul (.eqRefl _) (linearShiftSeq_at k E₀'))).eqSymm (.eqRefl _))
    exact hL.eqTrans ((congrMul ih (.eqRefl _)).eqTrans (hmid.eqTrans hR))

/-- Shifted scale-invariant Abel-Stirling bound with additive Mertens slack `K₀`:
for `E₀ ≥ 1`,
`2^S · (c · (E₀ + K₀))^{E₀} · ∏_{k < S} (c · (E₀ + K₀ + k + 1)) ≤
 (K₀ + 1)^{E₀} · (E₀ + S + K₀)^{K₀} · (c · (E₀ + S))^{E₀ + S}`. -/
theorem abel_shifted_linear_ratio_exp_lower {E₀ : PTm n} (c S K₀ : PTm n)
    (hE₀ : Γ ⊢[PRAAx] le one E₀) :
    Γ ⊢[PRAAx]
      le (pw two S * pw (c * (E₀ + K₀)) E₀ *
            ap2 (prodF scaledLinearShiftSeq) S (pairT c (E₀ + K₀)))
         (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀ * pw (c * (E₀ + S)) (E₀ + S)) := by
  have h1 : Γ ⊢[PRAAx]
      le (pw two S * pw (E₀ + K₀) E₀ * ap2 (prodF linearShiftSeq) S (E₀ + K₀))
         (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀ * pw (E₀ + S) (E₀ + S)) := by
    let lhs0 := pw two S * pw (E₀ + K₀) E₀ * ap2 (prodF linearShiftSeq) S (E₀ + K₀)
    have hK0_mul : Γ ⊢[PRAAx] le (E₀ + K₀) (E₀ * succ K₀) :=
      le_congr (.eqRefl _)
        ((congrMul (.eqRefl E₀) (succ_eq_add_one K₀)).eqTrans
          ((mul_add E₀ K₀ one).eqTrans
            ((congrAdd (.eqRefl _) (Common.mul_one_right E₀)).eqTrans (add_comm _ E₀)))).eqSymm
        (add_le_add_left E₀ (le_congr (one_mul K₀) (.eqRefl _) (mul_le_mul_right K₀ hE₀)))
    have hpow_shift : Γ ⊢[PRAAx] le (pw (E₀ + K₀) E₀) (pw (succ K₀) E₀ * pw E₀ E₀) :=
      le_congr (.eqRefl _) ((pw_mul_bases E₀ (succ K₀) E₀).eqTrans (mul_comm _ _))
        (pw_le_pw E₀ hK0_mul)
    have hlowK := pw_le_prod_linearShiftSeq (Γ := Γ) E₀ K₀
    have hupK := prod_linearShiftSeq_le_pow (Γ := Γ) (E₀ + S) K₀
    have htel := prod_linearShiftSeq_shift_telescopes (Γ := Γ) E₀ S K₀
    have habel := abel_linear_ratio_exp_lower S hE₀
    have h1_mul : Γ ⊢[PRAAx] le lhs0 (pw E₀ K₀ * lhs0) :=
      le_congr (one_mul lhs0) (.eqRefl _) (mul_le_mul_right lhs0 (pw_one_le hE₀ K₀))
    have hstep1 : Γ ⊢[PRAAx] le lhs0 (ap2 (prodF linearShiftSeq) K₀ E₀ * lhs0) :=
      le_trans h1_mul (mul_le_mul_right lhs0 hlowK)
    have htel_eq : Γ ⊢[PRAAx]
        ap2 (prodF linearShiftSeq) K₀ E₀ * lhs0 ≐
        (pw (E₀ + K₀) E₀ * (pw two S * ap2 (prodF linearShiftSeq) S E₀)) *
          ap2 (prodF linearShiftSeq) K₀ (E₀ + S) :=
      (show Γ ⊢[PRAAx]
          ap2 (prodF linearShiftSeq) K₀ E₀ *
            (pw two S * pw (E₀ + K₀) E₀ * ap2 (prodF linearShiftSeq) S (E₀ + K₀)) ≐
          pw two S * pw (E₀ + K₀) E₀ *
            (ap2 (prodF linearShiftSeq) K₀ E₀ * ap2 (prodF linearShiftSeq) S (E₀ + K₀)) by ipra_ring).eqTrans
        ((congrMul (.eqRefl _) htel).eqTrans
          (show Γ ⊢[PRAAx]
              pw two S * pw (E₀ + K₀) E₀ *
                (ap2 (prodF linearShiftSeq) S E₀ * ap2 (prodF linearShiftSeq) K₀ (E₀ + S)) ≐
              (pw (E₀ + K₀) E₀ * (pw two S * ap2 (prodF linearShiftSeq) S E₀)) *
                ap2 (prodF linearShiftSeq) K₀ (E₀ + S) by ipra_ring))
    have hstep3 := le_congr (.eqRefl lhs0) htel_eq hstep1
    have hstep4 := Common.mul_le_mul
      (mul_le_mul_right (pw two S * ap2 (prodF linearShiftSeq) S E₀) hpow_shift) hupK
    have hstep5 := le_congr
      (show Γ ⊢[PRAAx]
          pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀ *
            (pw two S * pw E₀ E₀ * ap2 (prodF linearShiftSeq) S E₀) ≐
          pw (succ K₀) E₀ * pw E₀ E₀ * (pw two S * ap2 (prodF linearShiftSeq) S E₀) *
            pw (E₀ + S + K₀) K₀ by ipra_ring)
      (.eqRefl _)
      (mul_le_mul_left (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀) habel)
    exact le_trans hstep3 (le_trans hstep4 hstep5)
  have hc_mul := mul_le_mul_left (pw c (E₀ + S)) h1
  have hL : Γ ⊢[PRAAx]
      pw two S * pw (c * (E₀ + K₀)) E₀ *
        ap2 (prodF scaledLinearShiftSeq) S (pairT c (E₀ + K₀)) ≐
      pw c (E₀ + S) *
        (pw two S * pw (E₀ + K₀) E₀ * ap2 (prodF linearShiftSeq) S (E₀ + K₀)) :=
    (congrMul (congrMul (.eqRefl _) (pw_mul_bases c (E₀ + K₀) E₀))
      (prod_scaledLinearShiftSeq_eq c (E₀ + K₀) S)).eqTrans
      ((show Γ ⊢[PRAAx]
          pw two S * (pw c E₀ * pw (E₀ + K₀) E₀) *
            (pw c S * ap2 (prodF linearShiftSeq) S (E₀ + K₀)) ≐
          (pw c E₀ * pw c S) *
            (pw two S * pw (E₀ + K₀) E₀ * ap2 (prodF linearShiftSeq) S (E₀ + K₀)) by ipra_ring).eqTrans
        (congrMul (pw_add c E₀ S).eqSymm (.eqRefl _)))
  have hR : Γ ⊢[PRAAx]
      pw c (E₀ + S) *
        (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀ * pw (E₀ + S) (E₀ + S)) ≐
      pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀ * pw (c * (E₀ + S)) (E₀ + S) :=
    (show Γ ⊢[PRAAx]
        pw c (E₀ + S) *
          (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀ * pw (E₀ + S) (E₀ + S)) ≐
        pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀ *
          (pw c (E₀ + S) * pw (E₀ + S) (E₀ + S)) by ipra_ring).eqTrans
      (congrMul (.eqRefl _) (pw_mul_bases c (E₀ + S) (E₀ + S)).eqSymm)
  exact le_congr hL.eqSymm hR hc_mul

-- ============================================================================
-- Section 4: `hdoub`-free dyadic-Abel bounds into `remaining` / `projectedProduct`
-- ============================================================================

private theorem abel_mertens_algebraic_cancel {Γ : List (Fm PTm n)}
    {wHS wS0 wH0 wSS prefH prefS prodL C_top C_bot rem E₀ S K₀ c m T : PTm n}
    (hmain : Γ ⊢[PRAAx]
      le (pw wHS ((E₀ + S) * (two * m * T)) * pw (pw wS0 E₀ * prefS) (two * m * T))
         (rem * pw wSS ((E₀ + S) * (two * m * T)) * pw (pw wH0 E₀ * prefH) (two * m * T)))
    (htop : Γ ⊢[PRAAx] le (c * (E₀ + S) * pw wSS (two * m)) (C_top * pw wHS (two * m)))
    (hbot0 : Γ ⊢[PRAAx] le (pw wH0 (two * m)) (C_bot * (c * (E₀ + K₀)) * pw wS0 (two * m)))
    (hpref : Γ ⊢[PRAAx] le (pw prefH (two * m)) (pw C_bot S * prodL * pw prefS (two * m)))
    (hwHS_pos : Γ ⊢[PRAAx] le one wHS)
    (hwS0_pos : Γ ⊢[PRAAx] le one wS0)
    (hprefS_pos : Γ ⊢[PRAAx] le one prefS)
    (hprodL_pos : Γ ⊢[PRAAx] le one prodL)
    (hc : Γ ⊢[PRAAx] le one c)
    (hE₀ : Γ ⊢[PRAAx] le two E₀)
    (hstirl : Γ ⊢[PRAAx]
      le (pw two (S * T) * pw (pw (c * (E₀ + K₀)) E₀ * prodL) T)
         (pw (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀) T * pw (c * (E₀ + S)) ((E₀ + S) * T))) :
    Γ ⊢[PRAAx]
      le (pw two (S * T))
         (pw (C_top * C_bot) ((E₀ + S) * T) *
           pw (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀) T * rem) := by
  let slack := pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀
  let WH := pw wHS ((E₀ + S) * (two * m * T))
  let PS := pw (pw wS0 E₀ * prefS) (two * m * T)
  let LS := pw (c * (E₀ + S)) ((E₀ + S) * T)
  let PL := pw (pw (c * (E₀ + K₀)) E₀ * prodL) T
  have hE1 : Γ ⊢[PRAAx] le one E₀ := le_trans one_le_two_da hE₀
  have hLS_pos : Γ ⊢[PRAAx] le one (c * (E₀ + S)) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hc (one_le_add_of_left S hE1))
  have hL0_pos : Γ ⊢[PRAAx] le one (c * (E₀ + K₀)) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hc (one_le_add_of_left K₀ hE1))
  have htop_pow : Γ ⊢[PRAAx]
      le (LS * pw wSS ((E₀ + S) * (two * m * T)))
         (pw C_top ((E₀ + S) * T) * WH) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw ((E₀ + S) * T) htop)
  have hbot0_pow : Γ ⊢[PRAAx]
      le (pw wH0 (E₀ * (two * m * T)))
         (pw C_bot (E₀ * T) * pw (c * (E₀ + K₀)) (E₀ * T) * pw wS0 (E₀ * (two * m * T))) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (E₀ * T) hbot0)
  have hpref_pow : Γ ⊢[PRAAx]
      le (pw prefH (two * m * T))
         (pw C_bot (S * T) * pw prodL T * pw prefS (two * m * T)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw T hpref)
  have hbot_all : Γ ⊢[PRAAx]
      le (pw (pw wH0 E₀ * prefH) (two * m * T))
         (pw C_bot ((E₀ + S) * T) * PL * PS) :=
    le_congr
      (by ipra_pow_eq)
      (by ipra_pow_eq)
      (Common.mul_le_mul hbot0_pow hpref_pow)
  have hcombine1 := mul_le_mul_left LS hmain
  have hcombine2 := le_trans hcombine1
    (le_congr
      (mul_rearr_combine (Γ := Γ) LS rem (pw wSS ((E₀ + S) * (two * m * T)))
        (pw (pw wH0 E₀ * prefH) (two * m * T)))
      (.eqRefl _)
      (mul_le_mul_left rem (Common.mul_le_mul htop_pow hbot_all)))
  have hW_pos : Γ ⊢[PRAAx] le one (WH * PS) :=
    le_congr (one_mul one) (.eqRefl _)
      (Common.mul_le_mul (pw_one_le hwHS_pos _)
        (pw_one_le (le_congr (one_mul one) (.eqRefl _)
          (Common.mul_le_mul (pw_one_le hwS0_pos E₀) hprefS_pos)) _))
  have hcancel_ws : Γ ⊢[PRAAx]
      le LS (pw (C_top * C_bot) ((E₀ + S) * T) * PL * rem) :=
    Common.mul_cancel_le hW_pos
      (le_congr
        (by ipra_ring : Γ ⊢[PRAAx] LS * (WH * PS) ≐ (WH * PS) * LS)
        (by ipra_pow_eq : Γ ⊢[PRAAx]
          rem * ((pw C_top ((E₀ + S) * T) * WH) * (pw C_bot ((E₀ + S) * T) * PL * PS)) ≐
          (WH * PS) * (pw (C_top * C_bot) ((E₀ + S) * T) * PL * rem))
        hcombine2)
  have hfinal_mul := Common.mul_le_mul hstirl hcancel_ws
  have hPL_LS_pos : Γ ⊢[PRAAx] le one (PL * LS) :=
    le_congr (one_mul one) (.eqRefl _)
      (Common.mul_le_mul
        (pw_one_le (le_congr (one_mul one) (.eqRefl _)
          (Common.mul_le_mul (pw_one_le hL0_pos E₀) hprodL_pos)) T)
        (pw_one_le hLS_pos ((E₀ + S) * T)))
  exact Common.mul_cancel_le hPL_LS_pos
    (le_congr
      (by ipra_ring : Γ ⊢[PRAAx] (pw two (S * T) * PL) * LS ≐ (PL * LS) * pw two (S * T))
      (by ipra_ring : Γ ⊢[PRAAx]
        (pw slack T * LS) * (pw (C_top * C_bot) ((E₀ + S) * T) * PL * rem) ≐
        (PL * LS) * (pw (C_top * C_bot) ((E₀ + S) * T) * pw slack T * rem))
      hfinal_mul)

/-- Unit-stride dyadic specialization of `abel_schedule_single_le_remaining`. -/
theorem dyadic_abel_single_le_remaining {D : PRAModel} {x : D.V}
    (G B : PTm 2) {X Y E₀ S z w K T : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hT : ∀ k, lt k S ∈ theory D x →
      le T (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
        width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) K) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw (weight natEulerTable G (inst2 dyadicEulerSchedule S E₀) z) ((E₀ + S) * (K * T)) *
          pw (pw (denominator natEulerTable (inst2 dyadicEulerSchedule zero E₀) z) E₀ *
              ap2 (prodF (abelShiftedPrefixPow (schedulePrefixDenom natEulerTable dyadicEulerSchedule)))
                S (pairT (pairT E₀ one) (pairT E₀ z)))
            (K * T))
      (remaining B X Y X w *
        pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) z) ((E₀ + S) * (K * T)) *
        pw (pw (weight natEulerTable G (inst2 dyadicEulerSchedule zero E₀) z) E₀ *
            ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable G dyadicEulerSchedule)))
              S (pairT (pairT E₀ one) (pairT E₀ z)))
          (K * T)) ∈ theory D x := by
  have h := abel_schedule_single_le_remaining
    G B dyadicEulerSchedule dyadicShellCap dyadicShellHalf
    (X := X) (Y := Y) (E₀ := E₀) (g := one) (S := S)
    (z_u := E₀) (z_g := pairT E₀ (pairT X Y)) (z := z) (w := w) (K := K) (T := T)
    hx
    (fun k _ => by ipra_derive [hE₀]; exact dyadicEulerSchedule_mono hE₀)
    (by ipra_derive [hE₀, hSY]; exact le_congr (two_add_dyadicEulerSchedule hE₀).eqSymm (.eqRefl _) hSY)
    (fun k _ => by ipra_derive [hE₀]; exact dyadicShellHalf_pos hE₀)
    (fun k _ => by ipra_derive [hE₀]; exact dyadicShell_large_base hE₀)
    (fun k _ => by
      ipra_derive [hE₀]
      exact le_congr
        (Combinatorics.BinomialTheorem.congrPw (.eqRefl two)
          (congrAdd (.eqRefl E₀) (one_mul k))).eqSymm
        (two_add_dyadicEulerSchedule hE₀).eqSymm
        (le_refl (pw two (E₀ + k))))
    (fun k _ => by ipra_derive [hE₀]; exact dyadicShell_cap_fit hE₀)
    hT hB_pos hB_sel
  ipra_derive [h]
  exact le_congr
    (congrMul (Combinatorics.BinomialTheorem.congrPw (.eqRefl _)
      (exp_unit_stride_eq E₀ S (K * T))) (.eqRefl _))
    (congrMul (congrMul (.eqRefl _) (Combinatorics.BinomialTheorem.congrPw (.eqRefl _)
      (exp_unit_stride_eq E₀ S (K * T)))) (.eqRefl _))
    h

/-- Unit-stride dyadic specialization of `abel_schedule_complementary_le_remaining`. -/
theorem dyadic_abel_complementary_le_remaining {D : PRAModel} {x : D.V}
    (H Sel G B : PTm 2) {X Y E₀ S z w m T : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hT : ∀ k, lt k S ∈ theory D x →
      le T (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
        width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 dyadicEulerSchedule (succ k) E₀) ∈ theory D x →
        le (inst2 dyadicEulerSchedule k E₀) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw (weight natEulerTable H (inst2 dyadicEulerSchedule S E₀) z) ((E₀ + S) * (two * m * T)) *
          pw (pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule zero E₀) z) E₀ *
              ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel dyadicEulerSchedule)))
                S (pairT (pairT E₀ one) (pairT E₀ z)))
            (two * m * T))
      (remaining B X Y X w *
        pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule S E₀) z) ((E₀ + S) * (two * m * T)) *
        pw (pw (weight natEulerTable H (inst2 dyadicEulerSchedule zero E₀) z) E₀ *
            ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable H dyadicEulerSchedule)))
              S (pairT (pairT E₀ one) (pairT E₀ z)))
          (two * m * T)) ∈ theory D x := by
  have h := abel_schedule_complementary_le_remaining
    H Sel G B dyadicEulerSchedule dyadicShellCap dyadicShellHalf
    (X := X) (Y := Y) (E₀ := E₀) (g := one) (S := S)
    (z_u := E₀) (z_g := pairT E₀ (pairT X Y)) (z := z) (w := w) (m := m) (T := T)
    hx
    (fun k _ => by ipra_derive [hE₀]; exact dyadicEulerSchedule_mono hE₀)
    (by ipra_derive [hE₀, hSY]; exact le_congr (two_add_dyadicEulerSchedule hE₀).eqSymm (.eqRefl _) hSY)
    (fun k _ => by ipra_derive [hE₀]; exact dyadicShellHalf_pos hE₀)
    (fun k _ => by ipra_derive [hE₀]; exact dyadicShell_large_base hE₀)
    (fun k _ => by
      ipra_derive [hE₀]
      exact le_congr
        (Combinatorics.BinomialTheorem.congrPw (.eqRefl two)
          (congrAdd (.eqRefl E₀) (one_mul k))).eqSymm
        (two_add_dyadicEulerSchedule hE₀).eqSymm
        (le_refl (pw two (E₀ + k))))
    (fun k _ => by ipra_derive [hE₀]; exact dyadicShell_cap_fit hE₀)
    hT cover hB_pos hB_sel
  ipra_derive [h]
  exact le_congr
    (congrMul (Combinatorics.BinomialTheorem.congrPw (.eqRefl _)
      (exp_unit_stride_eq E₀ S (two * m * T))) (.eqRefl _))
    (congrMul (congrMul (.eqRefl _) (Combinatorics.BinomialTheorem.congrPw (.eqRefl _)
      (exp_unit_stride_eq E₀ S (two * m * T)))) (.eqRefl _))
    h

/-- **`hdoub`-free dyadic-Abel bound under shifted linear Mertens hypotheses**. -/
theorem dyadic_abel_shifted_linear_mertens_le_remaining {D : PRAModel} {x : D.V}
    (H Sel G B : PTm 2) {X Y E₀ S K₀ c A₀ A₁ B₀ B₁ z w m T : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hc : le one c ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hT : ∀ k, lt k S ∈ theory D x →
      le T (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
        width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 dyadicEulerSchedule (succ k) E₀) ∈ theory D x →
        le (inst2 dyadicEulerSchedule k E₀) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H_top : le (c * (E₀ + S) * pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) z) m)
      (A₁ * pw (weight natEulerTable H (inst2 dyadicEulerSchedule S E₀) z) m) ∈ theory D x)
    (up_S_top : le (pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule S E₀) z) (two * m))
      (B₁ * (c * (E₀ + S)) *
        pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) z) (two * m)) ∈ theory D x)
    (up_H_node : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable H (inst2 dyadicEulerSchedule k E₀) z) m)
        (B₀ * (c * (E₀ + K₀ + k)) *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) m) ∈ theory D x)
    (low_S_node : ∀ k, le k S ∈ theory D x →
      le (c * (E₀ + K₀ + k) *
            pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) (two * m))
        (A₀ * pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule k E₀) z) (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (S * T))
      (pw (A₁ * A₁ * B₁ * (B₀ * B₀ * A₀)) ((E₀ + S) * T) *
        pw (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀) T *
        remaining B X Y X w) ∈ theory D x := by
  let u := dyadicEulerSchedule
  let P := pairT (pairT E₀ one) (pairT E₀ z)
  let wH := fun k => weight natEulerTable H (inst2 u k E₀) z
  let wS := fun k => weight natEulerTable Sel (inst2 u k E₀) z
  let prefH := ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable H u))) S P
  let prefS := ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel u))) S P
  let prodL := ap2 (prodF scaledLinearShiftSeq) S (pairT c (E₀ + K₀))
  let C_top := A₁ * A₁ * B₁
  let C_bot := B₀ * B₀ * A₀
  have hmain := dyadic_abel_complementary_le_remaining H Sel G B hx hE₀ hSY hT cover hB_pos hB_sel
  have htop : le (c * (E₀ + S) * pw (wS S) (two * m)) (C_top * pw (wH S) (two * m)) ∈ theory D x := by
    ipra_derive [low_H_top, up_S_top]
    exact complementary_top_ratio_lower low_H_top up_S_top
  have h0S : le zero S ∈ theory D x := of_derivation .nil (zero_le S)
  have hbot0 : le (pw (wH zero) (two * m))
      ((C_bot * (c * (E₀ + K₀))) * pw (wS zero) (two * m)) ∈ theory D x := by
    have hu0 := up_H_node zero h0S
    have hl0 := low_S_node zero h0S
    ipra_derive [hu0, hl0]
    exact le_congr (.eqRefl _) (congrMul (congrMul (.eqRefl C_bot)
      (congrMul (.eqRefl c) (add_zero (E₀ + K₀)))) (.eqRefl _))
      (complementary_node_ratio_upper hu0 hl0)
  have hpref : le (pw prefH (two * m))
      (pw C_bot S * prodL * pw prefS (two * m)) ∈ theory D x :=
    abelShiftedPrefixPow_unit_ratio_upper H Sel u scaledLinearShiftSeq
      (E₀ := E₀) (S := S) (z_u := E₀) (z := z) (z_L := pairT c (E₀ + K₀)) (C₀ := C_bot) (m := m)
      (fun k hk => by
        have huk := up_H_node (succ k) hk
        have hlk := low_S_node (succ k) hk
        ipra_derive [huk, hlk]
        exact le_congr (.eqRefl _)
          (congrMul (congrMul (.eqRefl C_bot) (scaledLinearShiftSeq_at k c (E₀ + K₀)).eqSymm)
            (.eqRefl _))
          (complementary_node_ratio_upper huk hlk))
  have hwHS_pos := weight_pos_da (D := D) (x := x) natEulerTable H (inst2 u S E₀) z
  have hwS0_pos := weight_pos_da (D := D) (x := x) natEulerTable Sel (inst2 u zero E₀) z
  have hprefS_pos : le one prefS ∈ theory D x :=
    of_derivation .nil (abelShiftedPrefixPow_weight_pos Sel u E₀ S E₀ z)
  have hprodL_pos : le one prodL ∈ theory D x := by
    ipra_derive [hc, hE₀]
    exact prod_scaledLinearShiftSeq_pos S hc (one_le_add_of_left K₀ (le_trans one_le_two_da hE₀))
  ipra_derive [hmain, htop, hbot0, hpref, hwHS_pos, hwS0_pos, hprefS_pos, hprodL_pos, hc, hE₀]
  exact abel_mertens_algebraic_cancel hmain htop hbot0 hpref
    hwHS_pos hwS0_pos hprefS_pos hprodL_pos hc hE₀
    (le_congr (by ipra_pow_eq) (by ipra_pow_eq)
      (pw_le_pw T (abel_shifted_linear_ratio_exp_lower c S K₀ (le_trans one_le_two_da hE₀))))

/-- Unit-constant (`A₀ = A₁ = B₀ = B₁ = 1`) corollary of
`dyadic_abel_shifted_linear_mertens_le_remaining`:
`2^{S · T} ≤ ((K₀ + 1)^{E₀} · (E₀ + S + K₀)^{K₀})^T · remaining B X Y X w`. -/
theorem dyadic_abel_unit_mertens_le_remaining {D : PRAModel} {x : D.V}
    (H Sel G B : PTm 2) {X Y E₀ S K₀ c z w m T : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hc : le one c ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hT : ∀ k, lt k S ∈ theory D x →
      le T (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
        width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 dyadicEulerSchedule (succ k) E₀) ∈ theory D x →
        le (inst2 dyadicEulerSchedule k E₀) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H_top : le (c * (E₀ + S) * pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) z) m)
      (pw (weight natEulerTable H (inst2 dyadicEulerSchedule S E₀) z) m) ∈ theory D x)
    (up_S_top : le (pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule S E₀) z) (two * m))
      (c * (E₀ + S) *
        pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) z) (two * m)) ∈ theory D x)
    (up_H_node : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable H (inst2 dyadicEulerSchedule k E₀) z) m)
        (c * (E₀ + K₀ + k) *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) m) ∈ theory D x)
    (low_S_node : ∀ k, le k S ∈ theory D x →
      le (c * (E₀ + K₀ + k) *
            pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) (two * m))
        (pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule k E₀) z) (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (S * T))
      (pw (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀) T * remaining B X Y X w) ∈ theory D x := by
  have h := dyadic_abel_shifted_linear_mertens_le_remaining
    H Sel G B (A₀ := one) (A₁ := one) (B₀ := one) (B₁ := one)
    hx hE₀ hc hSY hT cover
    (by ipra_derive [low_H_top]; exact le_congr (.eqRefl _) (one_mul _).eqSymm low_H_top)
    (by ipra_derive [up_S_top]; exact le_congr (.eqRefl _) (congrMul (one_mul _).eqSymm (.eqRefl _)) up_S_top)
    (fun k hk => by
      have h1 := up_H_node k hk
      ipra_derive [h1]; exact le_congr (.eqRefl _) (congrMul (one_mul _).eqSymm (.eqRefl _)) h1)
    (fun k hk => by
      have h1 := low_S_node k hk
      ipra_derive [h1]; exact le_congr (.eqRefl _) (one_mul _).eqSymm h1)
    hB_pos hB_sel
  ipra_derive [h]
  exact le_congr (.eqRefl _) (unit_const_pow_mul_eq ((E₀ + S) * T) _ _) h

/-- Projection of `dyadic_abel_unit_mertens_le_remaining` into
`projectedProduct w_prog primeOnlyProfile X Y z_w` for `1 ≤ X ≤ Y`. -/
theorem dyadic_abel_unit_mertens_le_projected_prime {D : PRAModel} {x : D.V}
    (w_prog H Sel G : PTm 2) {X Y E₀ S K₀ c z z_w m T : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hc : le one c ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hT : ∀ k, lt k S ∈ theory D x →
      le T (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
        width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 dyadicEulerSchedule (succ k) E₀) ∈ theory D x →
        le (inst2 dyadicEulerSchedule k E₀) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H_top : le (c * (E₀ + S) * pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) z) m)
      (pw (weight natEulerTable H (inst2 dyadicEulerSchedule S E₀) z) m) ∈ theory D x)
    (up_S_top : le (pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule S E₀) z) (two * m))
      (c * (E₀ + S) *
        pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) z) (two * m)) ∈ theory D x)
    (up_H_node : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable H (inst2 dyadicEulerSchedule k E₀) z) m)
        (c * (E₀ + K₀ + k) *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) m) ∈ theory D x)
    (low_S_node : ∀ k, le k S ∈ theory D x →
      le (c * (E₀ + K₀ + k) *
            pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) (two * m))
        (pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule k E₀) z) (two * m)) ∈ theory D x)
    (h_prime : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x →
      selected D x G i z → (LeanProofs.IPRA.AnalyticNumberTheory.Valuation.isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x →
      selected D x G i z → le (two * m) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (S * T))
      (pw (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀) T *
        projectedProduct w_prog primeOnlyProfile X Y z_w) ∈ theory D x := by
  have hrem := dyadic_abel_unit_mertens_le_remaining
    H Sel G (weightedPrimeBase w_prog) hx hE₀ hc hSY hT cover
    low_H_top up_S_top up_H_node low_S_node
    (fun j _ => of_derivation .nil (weightedPrimeBase_pos w_prog j z_w))
    (fun i hi hsel => by
      have hp := h_prime i hi hsel
      have hw := h_weight i hi hsel
      ipra_derive [hp, hw]
      exact weightedPrimeBase_sel_lower w_prog hp hw)
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _)
    (congrMul (.eqRefl _)
      ((product_layers (weightedPrimeBase w_prog) X Y z_w hx hxy).eqTrans
        (weighted_prime_product_layers w_prog X Y z_w hx hxy).eqSymm))
    hrem

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
