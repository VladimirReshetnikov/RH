import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.AbelProductSummationByParts

/-! # Global `hdoub`-free Abel schedule bounds for Euler products

Combines `AbelProductSummationByParts` with the single-window complementary
Euler estimates of `ComplementaryWindowPrimeProduct` and
`NatEulerSlotWindowBounds` to obtain global inequalities linking
`WeightedSelection.weight`, `WeightedSelection.denominator`, and
`ReciprocalWindow.remaining` across an arbitrary-length schedule `u : PTm 2`
with **zero per-shell `hdoub` hypothesis**.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open ReciprocalWindow (width column layer layerInput remaining product_layers)
open WeightedSelection (base denominator weight selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem mul_rot_right (a b c : PTm n) :
    Γ ⊢[PRAAx] a * (b * c) ≐ c * (a * b) := by ipra_ring

private theorem mul_four_interleave (a b c d : PTm n) :
    Γ ⊢[PRAAx] (a * b) * (c * d) ≐ (a * c) * (b * d) := by ipra_ring

private theorem stepW_prod_pow_eq {Γ : List (Fm PTm 1)} (G u : PTm 2) (k E₀ g z_u z K T : PTm 1) :
    Γ ⊢[PRAAx]
      pw (ap2 (prodF (abelWeightedStep (scheduleStepWeight natEulerTable G u))) (succ k)
            (pairT (pairT E₀ g) (pairT z_u z))) (K * T) ≐
      pw (ap2 (prodF (abelWeightedStep (scheduleStepWeight natEulerTable G u))) k
            (pairT (pairT E₀ g) (pairT z_u z))) (K * T) *
        pw (windowWeight natEulerTable G (inst2 u k z_u) (inst2 u (succ k) z_u) z)
          (K * (E₀ + g * k) * T) := by
  let P := pairT (pairT E₀ g) (pairT z_u z)
  let stepW := abelWeightedStep (scheduleStepWeight natEulerTable G u)
  have hSW : Γ ⊢[PRAAx] inst2 stepW k P ≐
      pw (windowWeight natEulerTable G (inst2 u k z_u) (inst2 u (succ k) z_u) z)
        (E₀ + g * k) :=
    (abelWeightedStep_at (scheduleStepWeight natEulerTable G u) k E₀ g (pairT z_u z)).eqTrans
      (Combinatorics.BinomialTheorem.congrPw
        (scheduleStepWeight_at natEulerTable G u k z_u z) (.eqRefl _))
  exact (Combinatorics.BinomialTheorem.congrPw
      ((prod_succ' stepW k P).eqTrans (congrMul (.eqRefl _) hSW)) (.eqRefl (K * T))).eqTrans
    ((pw_mul_bases _ _ (K * T)).eqTrans
      (congrMul (.eqRefl _) (show Γ ⊢[PRAAx]
        pw (pw (windowWeight natEulerTable G (inst2 u k z_u) (inst2 u (succ k) z_u) z)
          (E₀ + g * k)) (K * T) ≐
        pw (windowWeight natEulerTable G (inst2 u k z_u) (inst2 u (succ k) z_u) z)
          (K * (E₀ + g * k) * T) by ipra_pow_eq)))

private theorem stepD_prod_pow_eq {Γ : List (Fm PTm 1)} (u : PTm 2) (k E₀ g z_u z K T : PTm 1) :
    Γ ⊢[PRAAx]
      pw (ap2 (prodF (abelWeightedStep (scheduleStepDenom natEulerTable u))) (succ k)
            (pairT (pairT E₀ g) (pairT z_u z))) (K * T) ≐
      pw (ap2 (prodF (abelWeightedStep (scheduleStepDenom natEulerTable u))) k
            (pairT (pairT E₀ g) (pairT z_u z))) (K * T) *
        pw (windowDenominator natEulerTable (inst2 u k z_u) (inst2 u (succ k) z_u) z)
          (K * (E₀ + g * k) * T) := by
  let P := pairT (pairT E₀ g) (pairT z_u z)
  let stepD := abelWeightedStep (scheduleStepDenom natEulerTable u)
  have hSD : Γ ⊢[PRAAx] inst2 stepD k P ≐
      pw (windowDenominator natEulerTable (inst2 u k z_u) (inst2 u (succ k) z_u) z)
        (E₀ + g * k) :=
    (abelWeightedStep_at (scheduleStepDenom natEulerTable u) k E₀ g (pairT z_u z)).eqTrans
      (Combinatorics.BinomialTheorem.congrPw
        (scheduleStepDenom_at natEulerTable u k z_u z) (.eqRefl _))
  exact (Combinatorics.BinomialTheorem.congrPw
      ((prod_succ' stepD k P).eqTrans (congrMul (.eqRefl _) hSD)) (.eqRefl (K * T))).eqTrans
    ((pw_mul_bases _ _ (K * T)).eqTrans
      (congrMul (.eqRefl _) (show Γ ⊢[PRAAx]
        pw (pw (windowDenominator natEulerTable (inst2 u k z_u) (inst2 u (succ k) z_u) z)
          (E₀ + g * k)) (K * T) ≐
        pw (windowDenominator natEulerTable (inst2 u k z_u) (inst2 u (succ k) z_u) z)
          (K * (E₀ + g * k) * T) by ipra_pow_eq)))

-- ============================================================================
-- Section 1: Cross-power monotonicity and uniform single-window bounds
-- ============================================================================

/-- Re-export of `ComplementarySplitEstimates.windowDenominator_le`. -/
theorem windowDenominator_le_windowWeight {D : PRAModel} {x : D.V} (U G : PTm 2)
    (N₀ N₁ z : PTm 1) :
    le (windowDenominator U N₀ N₁ z) (windowWeight U G N₀ N₁ z) ∈ theory D x :=
  windowDenominator_le U G N₀ N₁ z

/-- For `d ≤ w` and `T ≤ B`, `w^T · d^B ≤ w^B · d^T` (no positivity needed). -/
theorem cross_pow_mono_of_le {d w T B : PTm n}
    (hdw : Γ ⊢[PRAAx] le d w) (hTB : Γ ⊢[PRAAx] le T B) :
    Γ ⊢[PRAAx] le (pw w T * pw d B) (pw w B * pw d T) := by
  have hB : Γ ⊢[PRAAx] B ≐ T + monus B T := eq_add_of_le hTB
  have hL : Γ ⊢[PRAAx] pw w T * pw d B ≐ (pw w T * pw d T) * pw d (monus B T) :=
    (congrMul (.eqRefl _) ((Combinatorics.BinomialTheorem.congrPw (.eqRefl d) hB).eqTrans
      (pw_add d T (monus B T)))).eqTrans (by ipra_ring)
  have hR : Γ ⊢[PRAAx] pw w B * pw d T ≐ (pw w T * pw d T) * pw w (monus B T) :=
    (congrMul ((Combinatorics.BinomialTheorem.congrPw (.eqRefl w) hB).eqTrans
      (pw_add w T (monus B T))) (.eqRefl _)).eqTrans (by ipra_ring)
  exact le_congr hL.eqSymm hR.eqSymm
    (mul_le_mul_left (pw w T * pw d T) (pw_le_pw (monus B T) hdw))

/-- Single-window uniform-exponent bound on `natEulerTable`:
whenever `T ≤ X_k · width X Y M_k`,
`w_G^{K · E_k · T} ≤ windowRemaining B X Y (2 + N₀) (2 + N₁) w · d^{K · E_k · T}`. -/
theorem natEuler_window_uniform_exp_le_windowRemaining {D : PRAModel} {x : D.V}
    (G B : PTm 2) {X Y N₀ N₁ M_k X_k E_k K T z w : PTm 1}
    (hx : le one X ∈ theory D x)
    (cut : le N₀ N₁ ∈ theory D x)
    (hXk : le one X_k ∈ theory D x)
    (h_large : le (two * X_k) (succ N₀) ∈ theory D x)
    (h_dyadic : le (pw two E_k) (two + N₀) ∈ theory D x)
    (h1M : le (two + N₁) (succ M_k) ∈ theory D x)
    (hT : le T (X_k * width X Y M_k) ∈ theory D x)
    (hB_pos : ∀ j, lt j (two + N₁) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) K) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw (windowWeight natEulerTable G N₀ N₁ z) (K * E_k * T))
      (windowRemaining B X Y (two + N₀) (two + N₁) w *
        pw (windowDenominator natEulerTable N₀ N₁ z) (K * E_k * T)) ∈ theory D x := by
  let wG := windowWeight natEulerTable G N₀ N₁ z
  let dW := windowDenominator natEulerTable N₀ N₁ z
  let cG := windowSelectedCount G N₀ N₁ z
  let QG := windowSelectedProduct natEulerTable G N₀ N₁ z
  let W := width X Y M_k
  have hw_cnt := windowWeight_pow_le_two_pow_count natEulerTable G (z := z) cut hXk
    (fun i _ hge => by ipra_derive [h_large, hge]; exact large_base_natEuler_of_le h_large hge)
  have hd_le_w := windowDenominator_le_windowWeight (D := D) (x := x) natEulerTable G N₀ N₁ z
  have hd_pos := windowDenominator_pos (D := D) (x := x) natEulerTable N₀ N₁ z
  have hQ_pow := two_pow_count_le_windowSelectedProduct_pow natEulerTable G (z := z) (E := E_k) (k := one) cut
    (fun i _ hge => by ipra_derive [h_dyadic, hge]; exact dyadic_floor_natEuler_of_le h_dyadic hge)
  have hrem := natEuler_window_pow_le_windowRemaining G B (Y := Y) (K := K)
    hx cut h1M (fun j hj _ => hB_pos j hj) hB_sel
  -- Step 1: reduce `wG^{X_k * W} ≤ 2^{cG * W} * dW^{X_k * W}` to `wG^T ≤ 2^{cG * W} * dW^T`.
  have hw_T : le (pw wG T) (pw two (cG * W) * pw dW T) ∈ theory D x := by
    ipra_derive [hw_cnt, hd_le_w, hd_pos, hT]
    have hpowW : _ ⊢[PRAAx] le (pw wG (X_k * W)) (pw two (cG * W) * pw dW (X_k * W)) :=
      le_congr
        (show _ ⊢[PRAAx] pw (pw wG X_k) W ≐ pw wG (X_k * W) by ipra_pow_eq)
        (show _ ⊢[PRAAx] pw (pw two cG * pw dW X_k) W ≐ pw two (cG * W) * pw dW (X_k * W) by
          ipra_pow_eq)
        (pw_le_pw W hw_cnt)
    have hcross := cross_pow_mono_of_le hd_le_w hT
    have hchain := le_trans hcross (mul_le_mul_right (pw dW T) hpowW)
    exact Common.mul_cancel_le (pw_one_le hd_pos (X_k * W))
      (le_congr (mul_comm _ _) (by ipra_ring) hchain)
  -- Step 2: raise to `K * E_k`, substitute `2^{cG * E_k} ≤ QG`, and embed into `windowRemaining`.
  ipra_derive [hw_T, hQ_pow, hrem]
  have hQ_one : _ ⊢[PRAAx] le (pw two (cG * E_k)) QG :=
    le_congr
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two)
        ((congrMul (.eqRefl E_k) (one_mul cG)).eqTrans (mul_comm E_k cG)))
      (pw_one QG)
      hQ_pow
  have h1 := le_congr
    (show _ ⊢[PRAAx] pw (pw wG T) (K * E_k) ≐ pw wG (K * E_k * T) by ipra_pow_eq)
    (show _ ⊢[PRAAx] pw (pw two (cG * W) * pw dW T) (K * E_k) ≐
      pw (pw two (cG * E_k)) (K * W) * pw dW (K * E_k * T) by ipra_pow_eq)
    (pw_le_pw (K * E_k) hw_T)
  have h2 := le_congr (.eqRefl _)
    (congrMul (show _ ⊢[PRAAx] pw QG (K * W) ≐ pw QG (K * W) from .eqRefl _) (.eqRefl _))
    (mul_le_mul_right (pw dW (K * E_k * T)) (pw_le_pw (K * W) hQ_one))
  have h3 := mul_le_mul_right (pw dW (K * E_k * T)) hrem
  exact le_trans h1 (le_trans h2 h3)

/-- `denominator`-free complementary single-window bound at weight `K = two * m`:
`w_H^{2m E_k T} ≤ w_{Sel}^{2m E_k T} · windowRemaining B X Y (2 + N₀) (2 + N₁) w`. -/
theorem natEuler_complementary_uniform_exp_le_windowRemaining {D : PRAModel} {x : D.V}
    (H Sel G B : PTm 2) {X Y N₀ N₁ M_k X_k E_k m T z w : PTm 1}
    (hx : le one X ∈ theory D x)
    (cut : le N₀ N₁ ∈ theory D x)
    (hXk : le one X_k ∈ theory D x)
    (h_large : le (two * X_k) (succ N₀) ∈ theory D x)
    (h_dyadic : le (pw two E_k) (two + N₀) ∈ theory D x)
    (h1M : le (two + N₁) (succ M_k) ∈ theory D x)
    (hT : le T (X_k * width X Y M_k) ∈ theory D x)
    (cover : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (hB_pos : ∀ j, lt j (two + N₁) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw (windowWeight natEulerTable H N₀ N₁ z) (two * m * E_k * T))
      (pw (windowWeight natEulerTable Sel N₀ N₁ z) (two * m * E_k * T) *
        windowRemaining B X Y (two + N₀) (two + N₁) w) ∈ theory D x := by
  let e := two * m * E_k * T
  let wH := windowWeight natEulerTable H N₀ N₁ z
  let wS := windowWeight natEulerTable Sel N₀ N₁ z
  let wG := windowWeight natEulerTable G N₀ N₁ z
  let dW := windowDenominator natEulerTable N₀ N₁ z
  let wr := windowRemaining B X Y (two + N₀) (two + N₁) w
  have hcov := windowWeight_cover_le (D := D) (x := x) natEulerTable (H := H) (S := Sel) (G := G)
    cut cover
  have hG := natEuler_window_uniform_exp_le_windowRemaining G B (Y := Y) (K := two * m)
    hx cut hXk h_large h_dyadic h1M hT hB_pos hB_sel
  have hd_pos := windowDenominator_pos (D := D) (x := x) natEulerTable N₀ N₁ z
  ipra_derive [hcov, hG, hd_pos]
  have hpow := le_congr (pw_mul_bases wH dW e) (pw_mul_bases wS wG e) (pw_le_pw e hcov)
  have hchain := le_trans hpow (mul_le_mul_left (pw wS e) hG)
  exact Common.mul_cancel_le (pw_one_le hd_pos e)
    (le_congr (mul_comm (pw wH e) (pw dW e)) (mul_rot_right (pw wS e) wr (pw dW e)) hchain)

-- ============================================================================
-- Section 2: Global `hdoub`-free Abel schedule theorems
-- ============================================================================

/-- **Global `hdoub`-free single-selector Abel schedule bound into `remaining`**. -/
theorem abel_schedule_single_le_remaining {D : PRAModel} {x : D.V}
    (G B u M_sched X_sched : PTm 2) {X Y E₀ g S z_u z_g z w K T : PTm 1}
    (hx : le one X ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (two + inst2 u S z_u) (succ Y) ∈ theory D x)
    (hXk : ∀ k, lt k S ∈ theory D x → le one (inst2 X_sched k z_g) ∈ theory D x)
    (h_large : ∀ k, lt k S ∈ theory D x →
      le (two * inst2 X_sched k z_g) (succ (inst2 u k z_u)) ∈ theory D x)
    (h_dyadic : ∀ k, lt k S ∈ theory D x →
      le (pw two (E₀ + g * k)) (two + inst2 u k z_u) ∈ theory D x)
    (hcap : ∀ k, lt k S ∈ theory D x →
      le (two + inst2 u (succ k) z_u) (succ (inst2 M_sched k z_g)) ∈ theory D x)
    (hT : ∀ k, lt k S ∈ theory D x →
      le T (inst2 X_sched k z_g * width X Y (inst2 M_sched k z_g)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 u S z_u) ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) K) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw (weight natEulerTable G (inst2 u S z_u) z) ((E₀ + g * S) * (K * T)) *
          pw (pw (denominator natEulerTable (inst2 u zero z_u) z) E₀ *
              ap2 (prodF (abelShiftedPrefixPow (schedulePrefixDenom natEulerTable u))) S
                (pairT (pairT E₀ g) (pairT z_u z)))
            (K * T))
      (remaining B X Y X w *
        pw (denominator natEulerTable (inst2 u S z_u) z) ((E₀ + g * S) * (K * T)) *
        pw (pw (weight natEulerTable G (inst2 u zero z_u) z) E₀ *
            ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable G u))) S
              (pairT (pairT E₀ g) (pairT z_u z)))
          (K * T)) ∈ theory D x := by
  let P := pairT (pairT E₀ g) (pairT z_u z)
  let stepW := abelWeightedStep (scheduleStepWeight natEulerTable G u)
  let stepD := abelWeightedStep (scheduleStepDenom natEulerTable u)
  let J₀ := two + inst2 u zero z_u
  let param := layerInput X Y (pairT X w)
  let ψ : Fm PTm 2 :=
    le (pw (ap2 (prodF stepW) (var 0) (Syn.shift P)) (Syn.shift (K * T)))
      (ap2 (prodF (offB (column B)))
          (monus (two + inst2 u (var 0) (Syn.shift z_u)) (Syn.shift J₀))
          (pairT (Syn.shift J₀) (Syn.shift param)) *
        pw (ap2 (prodF stepD) (var 0) (Syn.shift P)) (Syn.shift (K * T)))
  have hacc := term_induction_upto D x ψ trivial S
    (by
      simp only [ψ, subst_le, subst_ap2, subst_pairT, subst_inst2, PTm.subst_monus, PTm.subst_add,
        PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      have hemp := windowRemaining_empty (D := D) (x := x) B X Y J₀ w
      unfold windowRemaining at hemp
      ipra_derive [hemp]
      exact le_congr
        ((Combinatorics.BinomialTheorem.congrPw (prod_zero stepW P) (.eqRefl (K * T))).eqTrans
          (pw_base_one (K * T))).eqSymm
        ((congrMul hemp ((Combinatorics.BinomialTheorem.congrPw (prod_zero stepD P)
          (.eqRefl (K * T))).eqTrans (pw_base_one (K * T)))).eqTrans (one_mul one)).eqSymm
        (le_refl one))
    (fun k hk ih => by
      simp only [ψ, subst_le, subst_ap2, subst_pairT, subst_inst2, PTm.subst_monus, PTm.subst_add,
        PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at ih ⊢
      have hk_le : le k S ∈ theory D x := by ipra_derive [hk]; exact le_trans (le_succ_self k) hk
      have hu0_k := schedule_zero_le u hk_le hmono
      have huk_sk := hmono k hk
      have huk1_S := schedule_le_top u hk hmono
      have h1Y : le (two + inst2 u (succ k) z_u) (succ Y) ∈ theory D x := by
        ipra_derive [huk1_S, hSY]; exact le_trans (add_le_add_left two huk1_S) hSY
      have h0Y : le (two + inst2 u k z_u) (succ Y) ∈ theory D x := by
        ipra_derive [huk_sk, h1Y]; exact le_trans (add_le_add_left two huk_sk) h1Y
      have hsp := windowRemaining_split B (X := X) (Y := Y)
        (by ipra_derive [hu0_k]; exact add_le_add_left two hu0_k)
        (by ipra_derive [huk_sk]; exact add_le_add_left two huk_sk)
        (fun j hj => hB_pos j (by ipra_derive [hj, h0Y]; exact lt_of_lt_of_le hj h0Y))
      have hsh := natEuler_window_uniform_exp_le_windowRemaining G B
        (Y := Y) (K := K) (E_k := E₀ + g * k) (T := T)
        hx huk_sk (hXk k hk) (h_large k hk) (h_dyadic k hk) (hcap k hk) (hT k hk)
        (fun j hj => hB_pos j (by ipra_derive [hj, h1Y]; exact lt_of_lt_of_le hj h1Y))
        (fun i hi _ hsel => hB_sel i (by ipra_derive [hi, huk1_S]; exact lt_of_lt_of_le hi huk1_S) hsel)
      ipra_derive [ih, hsh, hsp]
      exact le_congr (stepW_prod_pow_eq G u k E₀ g z_u z K T).eqSymm
        ((congrMul hsp (stepD_prod_pow_eq u k E₀ g z_u z K T)).eqTrans
          (mul_four_interleave _ _ _ _)).eqSymm
        (Common.mul_le_mul ih hsh))
  simp only [ψ, subst_le, subst_ap2, subst_pairT, subst_inst2, PTm.subst_monus, PTm.subst_add,
    PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hacc
  have h0S := schedule_zero_le u (of_derivation .nil (le_refl S)) hmono
  have hsub := windowRemaining_sub_le_remaining B (X := X) (Y := Y)
    (by ipra_derive [h0S]; exact add_le_add_left two h0S) hSY hB_pos
  have habW := schedule_weight_abel_identity natEulerTable G u (E₀ := E₀) (g := g) (S := S)
    (z_u := z_u) (z := z) hmono
  have habD := schedule_denom_abel_identity natEulerTable u (E₀ := E₀) (g := g) (S := S)
    (z_u := z_u) (z := z) hmono
  ipra_derive [hacc, hsub, habW, habD]
  let rem := remaining B X Y X w
  let prefW := pw (weight natEulerTable G (inst2 u zero z_u) z) E₀ *
    ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable G u))) S P
  let prefD := pw (denominator natEulerTable (inst2 u zero z_u) z) E₀ *
    ap2 (prodF (abelShiftedPrefixPow (schedulePrefixDenom natEulerTable u))) S P
  have hstep1 := le_trans hacc (mul_le_mul_right _ hsub)
  have hmul := mul_le_mul_right (pw prefW (K * T) * pw prefD (K * T)) hstep1
  have hL := (mul_assoc (pw (ap2 (prodF stepW) S P) (K * T))
      (pw prefW (K * T)) (pw prefD (K * T))).eqSymm.eqTrans
    (congrMul
      ((pw_mul_bases _ _ (K * T)).eqSymm.eqTrans
        ((Combinatorics.BinomialTheorem.congrPw
          ((mul_assoc _ _ _).eqSymm.eqTrans habW) (.eqRefl (K * T))).eqTrans
          (show _ ⊢[PRAAx]
            pw (pw (weight natEulerTable G (inst2 u S z_u) z) (E₀ + g * S)) (K * T) ≐
            pw (weight natEulerTable G (inst2 u S z_u) z) ((E₀ + g * S) * (K * T)) by
              ipra_pow_eq)))
      (.eqRefl (pw prefD (K * T))))
  have hR := ((mul_assoc rem (pw (ap2 (prodF stepD) S P) (K * T))
      (pw prefW (K * T) * pw prefD (K * T))).eqTrans
    (congrMul (.eqRefl rem)
      ((congrMul (.eqRefl _) (mul_comm (pw prefW (K * T)) (pw prefD (K * T)))).eqTrans
        (mul_assoc _ _ _).eqSymm))).eqTrans
    ((mul_assoc rem _ (pw prefW (K * T))).eqSymm.eqTrans
    (congrMul (congrMul (.eqRefl rem)
      ((pw_mul_bases _ _ (K * T)).eqSymm.eqTrans
        ((Combinatorics.BinomialTheorem.congrPw
          ((mul_assoc _ _ _).eqSymm.eqTrans habD) (.eqRefl (K * T))).eqTrans
          (show _ ⊢[PRAAx]
            pw (pw (denominator natEulerTable (inst2 u S z_u) z) (E₀ + g * S)) (K * T) ≐
            pw (denominator natEulerTable (inst2 u S z_u) z) ((E₀ + g * S) * (K * T)) by
              ipra_pow_eq))))
      (.eqRefl (pw prefW (K * T)))))
  exact le_congr hL hR hmul

/-- **Global `hdoub`-free complementary Abel schedule bound into `remaining`**. -/
theorem abel_schedule_complementary_le_remaining {D : PRAModel} {x : D.V}
    (H Sel G B u M_sched X_sched : PTm 2) {X Y E₀ g S z_u z_g z w m T : PTm 1}
    (hx : le one X ∈ theory D x)
    (hmono : ∀ k, lt k S ∈ theory D x →
      le (inst2 u k z_u) (inst2 u (succ k) z_u) ∈ theory D x)
    (hSY : le (two + inst2 u S z_u) (succ Y) ∈ theory D x)
    (hXk : ∀ k, lt k S ∈ theory D x → le one (inst2 X_sched k z_g) ∈ theory D x)
    (h_large : ∀ k, lt k S ∈ theory D x →
      le (two * inst2 X_sched k z_g) (succ (inst2 u k z_u)) ∈ theory D x)
    (h_dyadic : ∀ k, lt k S ∈ theory D x →
      le (pw two (E₀ + g * k)) (two + inst2 u k z_u) ∈ theory D x)
    (hcap : ∀ k, lt k S ∈ theory D x →
      le (two + inst2 u (succ k) z_u) (succ (inst2 M_sched k z_g)) ∈ theory D x)
    (hT : ∀ k, lt k S ∈ theory D x →
      le T (inst2 X_sched k z_g * width X Y (inst2 M_sched k z_g)) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 u (succ k) z_u) ∈ theory D x → le (inst2 u k z_u) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 u S z_u) ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw (weight natEulerTable H (inst2 u S z_u) z) ((E₀ + g * S) * (two * m * T)) *
          pw (pw (weight natEulerTable Sel (inst2 u zero z_u) z) E₀ *
              ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel u))) S
                (pairT (pairT E₀ g) (pairT z_u z)))
            (two * m * T))
      (remaining B X Y X w *
        pw (weight natEulerTable Sel (inst2 u S z_u) z) ((E₀ + g * S) * (two * m * T)) *
        pw (pw (weight natEulerTable H (inst2 u zero z_u) z) E₀ *
            ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable H u))) S
              (pairT (pairT E₀ g) (pairT z_u z)))
          (two * m * T)) ∈ theory D x := by
  let P := pairT (pairT E₀ g) (pairT z_u z)
  let stepH := abelWeightedStep (scheduleStepWeight natEulerTable H u)
  let stepS := abelWeightedStep (scheduleStepWeight natEulerTable Sel u)
  let K := two * m
  let J₀ := two + inst2 u zero z_u
  let param := layerInput X Y (pairT X w)
  let ψ : Fm PTm 2 :=
    le (pw (ap2 (prodF stepH) (var 0) (Syn.shift P)) (Syn.shift (K * T)))
      (ap2 (prodF (offB (column B)))
          (monus (two + inst2 u (var 0) (Syn.shift z_u)) (Syn.shift J₀))
          (pairT (Syn.shift J₀) (Syn.shift param)) *
        pw (ap2 (prodF stepS) (var 0) (Syn.shift P)) (Syn.shift (K * T)))
  have hacc := term_induction_upto D x ψ trivial S
    (by
      simp only [ψ, subst_le, subst_ap2, subst_pairT, subst_inst2, PTm.subst_monus, PTm.subst_add,
        PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      have hemp := windowRemaining_empty (D := D) (x := x) B X Y J₀ w
      unfold windowRemaining at hemp
      ipra_derive [hemp]
      exact le_congr
        ((Combinatorics.BinomialTheorem.congrPw (prod_zero stepH P) (.eqRefl (K * T))).eqTrans
          (pw_base_one (K * T))).eqSymm
        ((congrMul hemp ((Combinatorics.BinomialTheorem.congrPw (prod_zero stepS P)
          (.eqRefl (K * T))).eqTrans (pw_base_one (K * T)))).eqTrans (one_mul one)).eqSymm
        (le_refl one))
    (fun k hk ih => by
      simp only [ψ, subst_le, subst_ap2, subst_pairT, subst_inst2, PTm.subst_monus, PTm.subst_add,
        PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at ih ⊢
      have hk_le : le k S ∈ theory D x := by ipra_derive [hk]; exact le_trans (le_succ_self k) hk
      have hu0_k := schedule_zero_le u hk_le hmono
      have huk_sk := hmono k hk
      have huk1_S := schedule_le_top u hk hmono
      have h1Y : le (two + inst2 u (succ k) z_u) (succ Y) ∈ theory D x := by
        ipra_derive [huk1_S, hSY]; exact le_trans (add_le_add_left two huk1_S) hSY
      have h0Y : le (two + inst2 u k z_u) (succ Y) ∈ theory D x := by
        ipra_derive [huk_sk, h1Y]; exact le_trans (add_le_add_left two huk_sk) h1Y
      have hsp := windowRemaining_split B (X := X) (Y := Y)
        (by ipra_derive [hu0_k]; exact add_le_add_left two hu0_k)
        (by ipra_derive [huk_sk]; exact add_le_add_left two huk_sk)
        (fun j hj => hB_pos j (by ipra_derive [hj, h0Y]; exact lt_of_lt_of_le hj h0Y))
      have hsh := natEuler_complementary_uniform_exp_le_windowRemaining H Sel G B
        (Y := Y) (m := m) (E_k := E₀ + g * k) (T := T)
        hx huk_sk (hXk k hk) (h_large k hk) (h_dyadic k hk) (hcap k hk) (hT k hk) (cover k hk)
        (fun j hj => hB_pos j (by ipra_derive [hj, h1Y]; exact lt_of_lt_of_le hj h1Y))
        (fun i hi _ hsel => hB_sel i (by ipra_derive [hi, huk1_S]; exact lt_of_lt_of_le hi huk1_S) hsel)
      ipra_derive [ih, hsh, hsp]
      exact le_congr (stepW_prod_pow_eq H u k E₀ g z_u z K T).eqSymm
        ((congrMul hsp (stepW_prod_pow_eq Sel u k E₀ g z_u z K T)).eqTrans
          (mul_four_interleave _ _ _ _)).eqSymm
        (Common.mul_le_mul ih (le_congr (.eqRefl _) (mul_comm _ _) hsh)))
  simp only [ψ, subst_le, subst_ap2, subst_pairT, subst_inst2, PTm.subst_monus, PTm.subst_add,
    PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hacc
  have h0S := schedule_zero_le u (of_derivation .nil (le_refl S)) hmono
  have hsub := windowRemaining_sub_le_remaining B (X := X) (Y := Y)
    (by ipra_derive [h0S]; exact add_le_add_left two h0S) hSY hB_pos
  have habH := schedule_weight_abel_identity natEulerTable H u (E₀ := E₀) (g := g) (S := S)
    (z_u := z_u) (z := z) hmono
  have habS := schedule_weight_abel_identity natEulerTable Sel u (E₀ := E₀) (g := g) (S := S)
    (z_u := z_u) (z := z) hmono
  ipra_derive [hacc, hsub, habH, habS]
  let rem := remaining B X Y X w
  let prefH := pw (weight natEulerTable H (inst2 u zero z_u) z) E₀ *
    ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable H u))) S P
  let prefS := pw (weight natEulerTable Sel (inst2 u zero z_u) z) E₀ *
    ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel u))) S P
  have hstep1 := le_trans hacc (mul_le_mul_right _ hsub)
  have hmul := mul_le_mul_right (pw prefH (K * T) * pw prefS (K * T)) hstep1
  have hL := (mul_assoc (pw (ap2 (prodF stepH) S P) (K * T))
      (pw prefH (K * T)) (pw prefS (K * T))).eqSymm.eqTrans
    (congrMul
      ((pw_mul_bases _ _ (K * T)).eqSymm.eqTrans
        ((Combinatorics.BinomialTheorem.congrPw
          ((mul_assoc _ _ _).eqSymm.eqTrans habH) (.eqRefl (K * T))).eqTrans
          (show _ ⊢[PRAAx]
            pw (pw (weight natEulerTable H (inst2 u S z_u) z) (E₀ + g * S)) (K * T) ≐
            pw (weight natEulerTable H (inst2 u S z_u) z) ((E₀ + g * S) * (K * T)) by
              ipra_pow_eq)))
      (.eqRefl (pw prefS (K * T))))
  have hR := ((mul_assoc rem (pw (ap2 (prodF stepS) S P) (K * T))
      (pw prefH (K * T) * pw prefS (K * T))).eqTrans
    (congrMul (.eqRefl rem)
      ((congrMul (.eqRefl _) (mul_comm (pw prefH (K * T)) (pw prefS (K * T)))).eqTrans
        (mul_assoc _ _ _).eqSymm))).eqTrans
    ((mul_assoc rem _ (pw prefH (K * T))).eqSymm.eqTrans
    (congrMul (congrMul (.eqRefl rem)
      ((pw_mul_bases _ _ (K * T)).eqSymm.eqTrans
        ((Combinatorics.BinomialTheorem.congrPw
          ((mul_assoc _ _ _).eqSymm.eqTrans habS) (.eqRefl (K * T))).eqTrans
          (show _ ⊢[PRAAx]
            pw (pw (weight natEulerTable Sel (inst2 u S z_u) z) (E₀ + g * S)) (K * T) ≐
            pw (weight natEulerTable Sel (inst2 u S z_u) z) ((E₀ + g * S) * (K * T)) by
              ipra_pow_eq))))
      (.eqRefl (pw prefH (K * T)))))
  exact le_congr hL hR hmul

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
