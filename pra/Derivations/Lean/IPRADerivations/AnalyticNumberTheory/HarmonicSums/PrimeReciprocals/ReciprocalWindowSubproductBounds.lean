import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ComplementaryWindowPrimeProduct

/-! # Reciprocal window subproduct bounds from complementary Euler windows

Relates window subproducts `(∏_{j ∈ [N₀, N₁)} b(j, z))^{width X Y M}` to the
full reciprocal-window product `remaining b X Y X z` and its layer form
`ap2 (prodF (layer b)) (monus Y X) (layerInput X Y z)`. Combines this with
`ComplementaryWindowPrimeProduct.complementary_window_doubling_product_lower`
to lower-bound `remaining (selectedPrimeFactor U G) X Y X z` directly.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open ReciprocalWindow (width column layer layerInput remaining initial_column product_layers)
open LeanProofs.IPRA.Foundations.RangeMaximum
  (maxT le_maxT_l le_maxT_r maxT_le maxT_eq_left maxT_eq_right)
open WeightedSelection (base denominator weight selected product_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem inst2_snd_pair' (f : PTm 2) (j a b : PTm n) :
    Γ ⊢[PRAAx]
      Syn.subst ![j, pairT a b] (Syn.subst ![var 0, sndT (var 1)] f) ≐ inst2 f j b := by
  have harg : (fun i : Fin 2 => Syn.subst ![j, pairT a b] (![var 0, sndT (var 1)] i)) =
      ![j, sndT (pairT a b)] := by
    funext i; fin_cases i <;> simp
  simp only [Syn.subst_subst]
  rw [harg]
  exact congrInst2 f (.eqRefl j) (snd_pair a b)

private theorem product_one_le_at {D : PRAModel} {x : D.V} (F : PTm 2) (N y : PTm 1)
    (h : ∀ j, lt j N ∈ theory D x → le one (inst2 F j y) ∈ theory D x) :
    le one (ap2 (prodF F) N y) ∈ theory D x := by
  have hraw := product_le (D := D) (x := x) (F := one) (G := F) (N := N) (z := y) (fun j hj => by
    have hj' := h j hj
    ipra_derive [hj']
    refine le_congr ?_ (.eqRefl (inst2 F j y)) hj'
    simp only [inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact .eqRefl _)
  have hones := of_derivation (M := D) (x := x) .nil
    ((prod_const_of one N one y (by
      ipra_enter [_hi]
      simp only [inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      exact .eqRefl _)).eqTrans (pw_base_one N))
  ipra_derive [hraw, hones]
  exact le_congr hones (.eqRefl _) hraw

-- ============================================================================
-- Section 1: Monotonicity and lower bounds for `ReciprocalWindow.width`
-- ============================================================================

/-- `width X Y` is antitone in its index argument when `1 ≤ X`. -/
theorem width_anti {X Y j k : PTm n} (hx : Γ ⊢[PRAAx] le one X) (hjk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (width X Y k) (width X Y j) := by
  have hmax : Γ ⊢[PRAAx] le (maxT X j) (maxT X k) :=
    maxT_le (le_maxT_l X k) (le_trans hjk (le_maxT_r X k))
  have hpos_j := Common.pos_of_one_le (le_trans hx (le_maxT_l X j))
  have hpos_k := Common.pos_of_one_le (le_trans hx (le_maxT_l X k))
  have hq : Γ ⊢[PRAAx] le (quo (X * Y) (maxT X k)) (quo (X * Y) (maxT X j)) :=
    Division.le_quo_of_mul_le hpos_j
      (le_trans (mul_le_mul_right _ hmax) (Division.mul_quo_le (x := X * Y) hpos_k))
  exact Order.monus_le_of_le_add (le_trans hq (Common.le_add_monus _ X))

/-- For `1 ≤ X` and `j ≤ X`, `width X Y j = Y ∸ X`. -/
theorem width_eq_sub_of_le {X Y j : PTm n} (hx : Γ ⊢[PRAAx] le one X) (hj : Γ ⊢[PRAAx] le j X) :
    Γ ⊢[PRAAx] width X Y j ≐ monus Y X :=
  congrMonus
    ((congrAp2 quoF (.eqRefl (X * Y)) (maxT_eq_left hj)).eqTrans
      (Division.quo_eq_mul (Common.pos_of_one_le hx) (.eqRefl (X * Y))))
    (.eqRefl X)

/-- Sufficient multiplicative condition for a lower bound on `width X Y M`:
if `1 ≤ X ≤ M` and `M · (X + W) ≤ X · Y`, then `W ≤ width X Y M`. -/
theorem width_lower_of_mul_le {X Y M W : PTm n} (hx : Γ ⊢[PRAAx] le one X)
    (hXM : Γ ⊢[PRAAx] le X M) (hmul : Γ ⊢[PRAAx] le (M * (X + W)) (X * Y)) :
    Γ ⊢[PRAAx] le W (width X Y M) := by
  have hpos_max := Common.pos_of_one_le (le_trans hx (le_maxT_l X M))
  have hmul' : Γ ⊢[PRAAx] le (maxT X M * (X + W)) (X * Y) :=
    le_congr (congrMul (maxT_eq_right hXM).eqSymm (.eqRefl (X + W))) (.eqRefl (X * Y)) hmul
  have hq : Γ ⊢[PRAAx] le (X + W) (quo (X * Y) (maxT X M)) :=
    Division.le_quo_of_mul_le hpos_max hmul'
  have hXQ : Γ ⊢[PRAAx] le X (quo (X * Y) (maxT X M)) :=
    le_trans (le_add_right X W) hq
  have hadd : Γ ⊢[PRAAx] le (W + X) (width X Y M + X) :=
    le_congr (add_comm X W) ((eq_add_of_le hXQ).eqTrans (add_comm X _)) hq
  exact le_of_add_le_add_right hadd

-- ============================================================================
-- Section 2: Window subproduct lower bounds into `remaining` and `layer`
-- ============================================================================

/-- Any subproduct over `[N₀, N₁)` with `N₁ ≤ succ M` and `M ≤ Y` of a positive
family `b(j, z) ≥ 1`, raised to `width X Y M`, divides/bounds below
`remaining b X Y X z`. -/
theorem windowProd_pow_width_le_remaining {D : PRAModel} {x : D.V} (b : PTm 2)
    {X Y N₀ N₁ M z : PTm 1} (hx : le one X ∈ theory D x)
    (h01 : le N₀ N₁ ∈ theory D x) (h1M : le N₁ (succ M) ∈ theory D x)
    (hMY : le M Y ∈ theory D x)
    (hb_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 b j z) ∈ theory D x) :
    le (pw (ap2 (prodF (offB b)) (monus N₁ N₀) (pairT N₀ z)) (width X Y M))
      (remaining b X Y X z) ∈ theory D x := by
  let col : PTm 2 := column b
  let param : PTm 1 := layerInput X Y (pairT X z)
  let W : PTm 1 := width X Y M
  have h1Y : le N₁ (succ Y) ∈ theory D x := by
    ipra_derive [h1M, hMY]
    exact le_trans h1M (Order.succ_le_succ hMY)
  have h0Y : le N₀ (succ Y) ∈ theory D x := by
    ipra_derive [h01, h1Y]
    exact le_trans h01 h1Y
  have hcol_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 col j param) ∈ theory D x := by
    intro j hj
    have hbj := hb_pos j hj
    ipra_derive [hbj]
    exact le_congr (.eqRefl one) (initial_column b X Y j z).eqSymm
      (pw_one_le hbj (width X Y j))
  have hpre_pos : le one (ap2 (prodF col) N₀ param) ∈ theory D x :=
    product_one_le_at col N₀ param (fun j hj => hcol_pos j (by
      ipra_derive [hj, h0Y]; exact lt_of_lt_of_le hj h0Y))
  have htail_pos : le one (ap2 (prodF (offB col)) (monus (succ Y) N₁) (pairT N₁ param)) ∈
      theory D x :=
    product_one_le_at (offB col) (monus (succ Y) N₁) (pairT N₁ param) (fun j hj => by
      have hlt : lt (N₁ + j) (succ Y) ∈ theory D x := by
        ipra_derive [h1Y, hj]
        exact lt_congr (.eqRefl _) (eq_add_of_le h1Y).eqSymm
          (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left N₁ hj))
      have hc := hcol_pos (N₁ + j) hlt
      ipra_derive [hc]
      exact le_congr (.eqRefl one) (inst2_offB_pair col j N₁ param).eqSymm hc)
  have hmid_le : le (ap2 (prodF (offB col)) (monus N₁ N₀) (pairT N₀ param))
      (remaining b X Y X z) ∈ theory D x := by
    ipra_derive [h01, h1Y, hpre_pos, htail_pos]
    have s1 := prod_split_of_le col (x := param) h1Y
    have s0 := prod_split_of_le col (x := param) h01
    have hmid_eq := s1.eqTrans (congrMul s0 (.eqRefl _))
    have h1 := le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (ap2 (prodF (offB col)) (monus N₁ N₀) (pairT N₀ param)) hpre_pos)
    have h2 := le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left (ap2 (prodF col) N₀ param *
        ap2 (prodF (offB col)) (monus N₁ N₀) (pairT N₀ param)) htail_pos)
    exact le_congr (.eqRefl _) hmid_eq.eqSymm (le_trans h1 h2)
  let baseZ : PTm 1 := pairT (pairT N₀ z) (pairT N₀ param)
  let bigZ : PTm 1 := pairT W baseZ
  let powBody : PTm 2 := pw (Syn.subst ![var 0, fstT (sndT (var 1))] (offB b)) (fstT (var 1))
  let colLift : PTm 2 := Syn.subst ![var 0, sndT (sndT (var 1))] (offB col)
  have hpow_at : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (j wv av bv : PTm k),
      Δ ⊢[PRAAx] inst2 powBody j (pairT wv (pairT av bv)) ≐ pw (inst2 (offB b) j av) wv := by
    intro k Δ j wv av bv
    have harg : (fun i : Fin 2 =>
        Syn.subst ![j, pairT wv (pairT av bv)] (![var 0, fstT (sndT (var 1))] i)) =
        ![j, fstT (sndT (pairT wv (pairT av bv)))] := by
      funext i; fin_cases i <;> simp [subst_fstT, subst_sndT]
    simp only [powBody, inst2, pw, subst_ap2, subst_fstT, Syn.subst_subst,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [harg]
    exact Combinatorics.BinomialTheorem.congrPw
      (congrInst2 (offB b) (.eqRefl j)
        ((congrFst (snd_pair wv (pairT av bv))).eqTrans (fst_pair av bv)))
      (fst_pair wv (pairT av bv))
  have hcol_at : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (j wv av bv : PTm k),
      Δ ⊢[PRAAx] inst2 colLift j (pairT wv (pairT av bv)) ≐ inst2 (offB col) j bv := by
    intro k Δ j wv av bv
    have harg : (fun i : Fin 2 =>
        Syn.subst ![j, pairT wv (pairT av bv)] (![var 0, sndT (sndT (var 1))] i)) =
        ![j, sndT (sndT (pairT wv (pairT av bv)))] := by
      funext i; fin_cases i <;> simp [subst_sndT]
    simp only [colLift, inst2, Syn.subst_subst]
    rw [harg]
    exact congrInst2 (offB col) (.eqRefl j)
      ((congrSnd (snd_pair wv (pairT av bv))).eqTrans (snd_pair av bv))
  have hraw := product_le (D := D) (x := x)
    (F := powBody) (G := colLift) (N := monus N₁ N₀) (z := bigZ) (fun j hj => by
      have hlt_N1 : lt (N₀ + j) N₁ ∈ theory D x := by
        ipra_derive [h01, hj]
        exact lt_congr (.eqRefl _) (eq_add_of_le h01).eqSymm
          (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left N₀ hj))
      have hle_M : le (N₀ + j) M ∈ theory D x := by
        ipra_derive [hlt_N1, h1M]
        exact Order.le_of_lt_succ (lt_of_lt_of_le hlt_N1 h1M)
      have hlt_Y : lt (N₀ + j) (succ Y) ∈ theory D x := by
        ipra_derive [hle_M, hMY]
        exact Order.lt_succ_of_le (le_trans hle_M hMY)
      have hbj := hb_pos (N₀ + j) hlt_Y
      ipra_derive [hx, hle_M, hbj]
      exact le_congr
        ((hpow_at j W (pairT N₀ z) (pairT N₀ param)).eqTrans
          (Combinatorics.BinomialTheorem.congrPw (inst2_offB_pair b j N₀ z) (.eqRefl W))).eqSymm
        ((hcol_at j W (pairT N₀ z) (pairT N₀ param)).eqTrans
          ((inst2_offB_pair col j N₀ param).eqTrans (initial_column b X Y (N₀ + j) z))).eqSymm
        (pw_le_pw_exp hbj (width_anti hx hle_M)))
  have hpow_eq : (ap2 (prodF powBody) (monus N₁ N₀) bigZ ≐
      pw (ap2 (prodF (offB b)) (monus N₁ N₀) (pairT N₀ z)) W) ∈ theory D x := by
    have hp := of_derivation (M := D) (x := x) .nil
      (prod_pw_const (offB b) (monus N₁ N₀) (pairT N₀ z) W)
    have hcongr : (ap2 (prodF powBody) (monus N₁ N₀) bigZ ≐
        ap2 (prodF (pw (Syn.subst ![var 0, sndT (var 1)] (offB b)) (fstT (var 1))))
          (monus N₁ N₀) (pairT W (pairT N₀ z))) ∈ theory D x := by
      ipra_derive []
      refine prod_congr_bounded powBody
        (pw (Syn.subst ![var 0, sndT (var 1)] (offB b)) (fstT (var 1)))
        bigZ (pairT W (pairT N₀ z)) (monus N₁ N₀) (.allImpI ?_)
      simp only [bigZ, baseZ, shift_pairT]
      exact (hpow_at (var 0) (Syn.shift W) (pairT (Syn.shift N₀) (Syn.shift z))
        (pairT (Syn.shift N₀) (Syn.shift param))).eqTrans (by
          simp only [inst2, pw, subst_ap2, subst_fstT, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact (Combinatorics.BinomialTheorem.congrPw
            (inst2_snd_pair' (offB b) (var 0) (Syn.shift W) (pairT (Syn.shift N₀) (Syn.shift z)))
            (fst_pair (Syn.shift W) (pairT (Syn.shift N₀) (Syn.shift z)))).eqSymm)
    ipra_derive [hp, hcongr]
    exact hcongr.eqTrans hp.eqSymm
  have hcol_eq : (ap2 (prodF colLift) (monus N₁ N₀) bigZ ≐
      ap2 (prodF (offB col)) (monus N₁ N₀) (pairT N₀ param)) ∈ theory D x := by
    ipra_derive []
    refine prod_congr_bounded colLift (offB col) bigZ (pairT N₀ param) (monus N₁ N₀)
      (.allImpI ?_)
    simp only [bigZ, baseZ, shift_pairT]
    exact hcol_at (var 0) (Syn.shift W) (pairT (Syn.shift N₀) (Syn.shift z))
      (pairT (Syn.shift N₀) (Syn.shift param))
  ipra_derive [hraw, hpow_eq, hcol_eq, hmid_le]
  exact le_trans (le_congr hpow_eq hcol_eq hraw) hmid_le

/-- Specialization of `windowProd_pow_width_le_remaining` to `selectedPrimeFactor U G`. -/
theorem windowSelectedProduct_pow_width_le_remaining {D : PRAModel} {x : D.V} (U G : PTm 2)
    {X Y N₀ N₁ M z : PTm 1} (hx : le one X ∈ theory D x)
    (h01 : le N₀ N₁ ∈ theory D x) (h1M : le N₁ (succ M) ∈ theory D x)
    (hMY : le M Y ∈ theory D x) :
    le (pw (windowSelectedProduct U G N₀ N₁ z) (width X Y M))
      (remaining (selectedPrimeFactor U G) X Y X z) ∈ theory D x :=
  windowProd_pow_width_le_remaining (selectedPrimeFactor U G) hx h01 h1M hMY
    (fun j _ => of_derivation .nil (selectedPrimeFactor_pos U G j z))

/-- Layer-product form of `windowSelectedProduct_pow_width_le_remaining`. -/
theorem windowSelectedProduct_pow_width_le_layers {D : PRAModel} {x : D.V} (U G : PTm 2)
    {X Y N₀ N₁ M z : PTm 1} (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (h01 : le N₀ N₁ ∈ theory D x) (h1M : le N₁ (succ M) ∈ theory D x)
    (hMY : le M Y ∈ theory D x) :
    le (pw (windowSelectedProduct U G N₀ N₁ z) (width X Y M))
      (ap2 (prodF (layer (selectedPrimeFactor U G))) (monus Y X) (layerInput X Y z)) ∈
      theory D x := by
  have hrem := windowSelectedProduct_pow_width_le_remaining (D := D) (x := x) U G (z := z)
    hx h01 h1M hMY
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (product_layers (selectedPrimeFactor U G) X Y z hx hxy) hrem

/-- Chains `complementary_window_doubling_product_lower` directly into the
reciprocal-window product `remaining (selectedPrimeFactor U G) X Y X z`. -/
theorem complementary_doubling_le_reciprocal_window {D : PRAModel} {x : D.V} (U : PTm 2)
    {H S G : PTm 2} {X Y N₀ N₁ M z m X₀ E L₀ L₁ A₀ A₁ B₀ B₁ : PTm 1}
    (hx : le one X ∈ theory D x) (cut : le N₀ N₁ ∈ theory D x)
    (h1M : le N₁ (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x)
    (hX₀ : le one X₀ ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
    (hC_pos : le one (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) ∈ theory D x)
    (hdoub : le (two * (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀)) L₁ ∈ theory D x)
    (large_base : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      le (two * X₀) (inst2 (base U) i z) ∈ theory D x)
    (dyadic_floor : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      le (pw two E) (succ (inst2 (base U) i z)) ∈ theory D x)
    (cover : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z)
    (low_H₁ : le (L₁ * pw (denominator U N₁ z) m) (A₁ * pw (weight U H N₁ z) m) ∈ theory D x)
    (up_H₀ : le (pw (weight U H N₀ z) m) (B₀ * L₀ * pw (denominator U N₀ z) m) ∈ theory D x)
    (up_S₁ : le (pw (weight U S N₁ z) (two * m))
      (B₁ * L₁ * pw (denominator U N₁ z) (two * m)) ∈ theory D x)
    (low_S₀ : le (L₀ * pw (denominator U N₀ z) (two * m))
      (A₀ * pw (weight U S N₀ z) (two * m)) ∈ theory D x) :
    le (pw two (X₀ * E * width X Y M))
      (pw (remaining (selectedPrimeFactor U G) X Y X z) (two * m)) ∈ theory D x := by
  have h2 := complementary_window_doubling_product_lower U cut hX₀ hL₀ hL₁ hC_pos hdoub
    large_base dyadic_floor cover low_H₁ up_H₀ up_S₁ low_S₀
  have hrem := windowSelectedProduct_pow_width_le_remaining (D := D) (x := x) U G (z := z)
    hx cut h1M hMY
  ipra_derive [h2, hrem]
  let Q := windowSelectedProduct U G N₀ N₁ z
  let W := width X Y M
  let R := remaining (selectedPrimeFactor U G) X Y X z
  have h1 := le_congr
    (show [le (pw two (X₀ * E)) (pw Q (two * m)), le (pw Q W) R] ⊢[PRAAx]
      pw (pw two (X₀ * E)) W ≐ pw two (X₀ * E * W) by ipra_pow_eq)
    (show [le (pw two (X₀ * E)) (pw Q (two * m)), le (pw Q W) R] ⊢[PRAAx]
      pw (pw Q (two * m)) W ≐ pw (pw Q W) (two * m) by ipra_pow_eq)
    (pw_le_pw W h2)
  exact le_trans h1 (pw_le_pw (two * m) hrem)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
