import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.NatEulerSlotWindowBounds

/-! # Disjoint multi-window accumulation inside `ReciprocalWindow.remaining`

Defines `windowRemaining B X Y J₀ J₁ w` for the subproduct of
`ReciprocalWindow.column B` over `[J₀, J₁)`, proves its positivity, interval
splitting, and disjoint-pair embedding into `remaining B X Y X w`, and combines
two disjoint complementary Euler windows on `natEulerTable` into a single
additive-exponent lower bound on `remaining` and `layer` with exact `2 · m`
cancellation.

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
open WeightedSelection (base denominator weight selected product_le)

private theorem product_one_le_dj {D : PRAModel} {x : D.V} (F : PTm 2) (N y : PTm 1)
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
-- Section 1: Interval algebra for `windowRemaining`
-- ============================================================================

/-- Subproduct of `ReciprocalWindow.column B` over the index interval `[J₀, J₁)`. -/
def windowRemaining (B : PTm 2) (X Y J₀ J₁ w : PTm 1) : PTm 1 :=
  ap2 (prodF (offB (column B))) (monus J₁ J₀) (pairT J₀ (layerInput X Y (pairT X w)))

/-- If `1 ≤ inst2 B j w` on `[J₀, J₁)`, then `1 ≤ windowRemaining B X Y J₀ J₁ w`. -/
theorem windowRemaining_pos {D : PRAModel} {x : D.V} (B : PTm 2) {X Y J₀ J₁ w : PTm 1}
    (h01 : le J₀ J₁ ∈ theory D x)
    (hB_pos : ∀ j, lt j J₁ ∈ theory D x → le J₀ j ∈ theory D x →
      le one (inst2 B j w) ∈ theory D x) :
    le one (windowRemaining B X Y J₀ J₁ w) ∈ theory D x :=
  product_one_le_dj (offB (column B)) (monus J₁ J₀) (pairT J₀ (layerInput X Y (pairT X w)))
    (fun t ht => by
      have hlt : lt (J₀ + t) J₁ ∈ theory D x := by
        ipra_derive [h01, ht]
        exact lt_congr (.eqRefl _) (eq_add_of_le h01).eqSymm
          (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left J₀ ht))
      have hge : le J₀ (J₀ + t) ∈ theory D x := of_derivation .nil (le_add_right J₀ t)
      have hb := hB_pos (J₀ + t) hlt hge
      ipra_derive [hb]
      exact le_congr (.eqRefl one)
        ((inst2_offB_pair (column B) t J₀ (layerInput X Y (pairT X w))).eqTrans
          (initial_column B X Y (J₀ + t) w)).eqSymm
        (pw_one_le hb (width X Y (J₀ + t))))

/-- Starting at `zero` recovers the plain prefix product of `column B`. -/
theorem windowRemaining_zero_eq {D : PRAModel} {x : D.V} (B : PTm 2) (X Y J w : PTm 1) :
    (windowRemaining B X Y zero J w ≐
      ap2 (prodF (column B)) J (layerInput X Y (pairT X w))) ∈ theory D x := by
  ipra_derive []
  have hs := prod_split_of_le (Γ := []) (column B) (x := layerInput X Y (pairT X w)) (zero_le J)
  exact ((congrMul (prod_zero (column B) (layerInput X Y (pairT X w))) (.eqRefl _)).eqTrans
    (one_mul _)).eqSymm.eqTrans hs.eqSymm

/-- The full interval `[zero, succ Y)` equals `ReciprocalWindow.remaining B X Y X w`. -/
theorem windowRemaining_full_eq {D : PRAModel} {x : D.V} (B : PTm 2) (X Y w : PTm 1) :
    (windowRemaining B X Y zero (succ Y) w ≐ remaining B X Y X w) ∈ theory D x :=
  windowRemaining_zero_eq B X Y (succ Y) w

/-- Interval multiplicativity of `windowRemaining` for `J₀ ≤ J₁ ≤ J₂`. -/
theorem windowRemaining_split {D : PRAModel} {x : D.V} (B : PTm 2) {X Y J₀ J₁ J₂ w : PTm 1}
    (h01 : le J₀ J₁ ∈ theory D x) (h12 : le J₁ J₂ ∈ theory D x)
    (hB_pos : ∀ j, lt j J₁ ∈ theory D x → le one (inst2 B j w) ∈ theory D x) :
    (windowRemaining B X Y J₀ J₂ w ≐
      windowRemaining B X Y J₀ J₁ w * windowRemaining B X Y J₁ J₂ w) ∈ theory D x := by
  let col : PTm 2 := column B
  let param : PTm 1 := layerInput X Y (pairT X w)
  have hpre_pos : le one (ap2 (prodF col) J₀ param) ∈ theory D x :=
    product_one_le_dj col J₀ param (fun j hj => by
      have hb := hB_pos j (by ipra_derive [hj, h01]; exact lt_of_lt_of_le hj h01)
      ipra_derive [hb]
      exact le_congr (.eqRefl one) (initial_column B X Y j w).eqSymm
        (pw_one_le hb (width X Y j)))
  ipra_derive [h01, h12, hpre_pos]
  have p02 := prod_split_of_le col (x := param) (le_trans h01 h12)
  have p01 := prod_split_of_le col (x := param) h01
  have p12 := prod_split_of_le col (x := param) h12
  exact Common.mul_cancel_eq (Common.pos_of_one_le hpre_pos)
    (p02.eqSymm.eqTrans (p12.eqTrans ((congrMul p01 (.eqRefl _)).eqTrans (mul_assoc _ _ _))))

/-- Any two disjoint sub-windows `J₀ ≤ J₁ ≤ J₂ ≤ J₃ ≤ succ Y` multiply below
`remaining B X Y X w` whenever `1 ≤ B` on `[0, succ Y)`. -/
theorem windowRemaining_disjoint_pair_le_remaining {D : PRAModel} {x : D.V} (B : PTm 2)
    {X Y J₀ J₁ J₂ J₃ w : PTm 1}
    (h01 : le J₀ J₁ ∈ theory D x) (h12 : le J₁ J₂ ∈ theory D x)
    (h23 : le J₂ J₃ ∈ theory D x) (h3Y : le J₃ (succ Y) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x) :
    le (windowRemaining B X Y J₀ J₁ w * windowRemaining B X Y J₂ J₃ w)
      (remaining B X Y X w) ∈ theory D x := by
  have h1Y : le J₁ (succ Y) ∈ theory D x := by
    ipra_derive [h12, h23, h3Y]; exact le_trans h12 (le_trans h23 h3Y)
  have h2Y : le J₂ (succ Y) ∈ theory D x := by
    ipra_derive [h23, h3Y]; exact le_trans h23 h3Y
  have h02 : le J₀ J₂ ∈ theory D x := by ipra_derive [h01, h12]; exact le_trans h01 h12
  have h03 : le J₀ J₃ ∈ theory D x := by ipra_derive [h02, h23]; exact le_trans h02 h23
  have p_0 := windowRemaining_pos B (X := X) (Y := Y) (of_derivation .nil (zero_le J₀))
    (fun j hj _ => hB_pos j (by
      ipra_derive [hj, h03, h3Y]; exact lt_of_lt_of_le hj (le_trans h03 h3Y)))
  have p_gap := windowRemaining_pos B (X := X) (Y := Y) h12
    (fun j hj _ => hB_pos j (by ipra_derive [hj, h2Y]; exact lt_of_lt_of_le hj h2Y))
  have p_tail := windowRemaining_pos B (X := X) (Y := Y) h3Y
    (fun j hj _ => hB_pos j hj)
  have s_0 := windowRemaining_split B (X := X) (Y := Y) (of_derivation .nil (zero_le J₀))
    (by ipra_derive [h03, h3Y]; exact le_trans h03 h3Y)
    (fun j hj => hB_pos j (by
      ipra_derive [hj, h03, h3Y]; exact lt_of_lt_of_le hj (le_trans h03 h3Y)))
  have s_1 := windowRemaining_split B (X := X) (Y := Y) h01 (by ipra_derive [h12, h2Y]; exact le_trans h12 h2Y)
    (fun j hj => hB_pos j (by ipra_derive [hj, h1Y]; exact lt_of_lt_of_le hj h1Y))
  have s_2 := windowRemaining_split B (X := X) (Y := Y) h12 (by ipra_derive [h23, h3Y]; exact le_trans h23 h3Y)
    (fun j hj => hB_pos j (by ipra_derive [hj, h2Y]; exact lt_of_lt_of_le hj h2Y))
  have s_3 := windowRemaining_split B (X := X) (Y := Y) h23 h3Y
    (fun j hj => hB_pos j (by ipra_derive [hj, h3Y]; exact lt_of_lt_of_le hj h3Y))
  have hfull := windowRemaining_full_eq (D := D) (x := x) B X Y w
  ipra_derive [p_0, p_gap, p_tail, s_0, s_1, s_2, s_3, hfull]
  let wPre := windowRemaining B X Y zero J₀ w
  let wA := windowRemaining B X Y J₀ J₁ w
  let wGap := windowRemaining B X Y J₁ J₂ w
  let wB := windowRemaining B X Y J₂ J₃ w
  let wTail := windowRemaining B X Y J₃ (succ Y) w
  have heq : [le one wPre, le one wGap, le one wTail,
      windowRemaining B X Y zero (succ Y) w ≐ wPre * windowRemaining B X Y J₀ (succ Y) w,
      windowRemaining B X Y J₀ (succ Y) w ≐ wA * windowRemaining B X Y J₁ (succ Y) w,
      windowRemaining B X Y J₁ (succ Y) w ≐ wGap * windowRemaining B X Y J₂ (succ Y) w,
      windowRemaining B X Y J₂ (succ Y) w ≐ wB * wTail,
      windowRemaining B X Y zero (succ Y) w ≐ remaining B X Y X w] ⊢[PRAAx]
      (wA * wB) * (wPre * wGap * wTail) ≐ remaining B X Y X w :=
    (by ipra_ring : _ ⊢[PRAAx] (wA * wB) * (wPre * wGap * wTail) ≐
      wPre * (wA * (wGap * (wB * wTail)))).eqTrans
      ((congrMul (.eqRefl wPre) (congrMul (.eqRefl wA) (congrMul (.eqRefl wGap) s_3.eqSymm))).eqTrans
        ((congrMul (.eqRefl wPre) (congrMul (.eqRefl wA) s_2.eqSymm)).eqTrans
          ((congrMul (.eqRefl wPre) s_1.eqSymm).eqTrans (s_0.eqSymm.eqTrans hfull))))
  have hfac := Common.one_le_mul _ _ (Common.one_le_mul _ _ p_0 p_gap) p_tail
  exact le_congr (Common.mul_one_right (wA * wB)) heq
    (mul_le_mul_left (wA * wB) hfac)

-- ============================================================================
-- Section 2: Disjoint multi-window `natEulerTable` bounds
-- ============================================================================

/-- Immediate `windowRemaining` restatement of `natEuler_window_pow_le_sub_column`. -/
theorem natEuler_window_pow_le_windowRemaining {D : PRAModel} {x : D.V} (G B : PTm 2)
    {X Y N₀ N₁ M K z w : PTm 1} (hx : le one X ∈ theory D x)
    (h01 : le N₀ N₁ ∈ theory D x) (h1M : le (two + N₁) (succ M) ∈ theory D x)
    (hB_pos : ∀ j, lt j (two + N₁) ∈ theory D x → le (two + N₀) j ∈ theory D x →
      le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) K) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw (windowSelectedProduct natEulerTable G N₀ N₁ z) (K * width X Y M))
      (windowRemaining B X Y (two + N₀) (two + N₁) w) ∈ theory D x :=
  natEuler_window_pow_le_sub_column G B (Y := Y) hx h01 h1M hB_pos hB_sel

/-- Disjoint pair of `natEulerTable` Euler windows embedded simultaneously into
`remaining B X Y X w`. -/
theorem natEuler_disjoint_pair_pow_le_remaining {D : PRAModel} {x : D.V} (G B : PTm 2)
    {X Y N₀ N₁ N₂ N₃ M₁ M₂ K z w : PTm 1} (hx : le one X ∈ theory D x)
    (h01 : le N₀ N₁ ∈ theory D x) (h12 : le N₁ N₂ ∈ theory D x) (h23 : le N₂ N₃ ∈ theory D x)
    (h1M : le (two + N₁) (succ M₁) ∈ theory D x) (h3M : le (two + N₃) (succ M₂) ∈ theory D x)
    (hM2Y : le M₂ Y ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel1 : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) K) (inst2 B (succ (succ i)) w) ∈ theory D x)
    (hB_sel2 : ∀ i, lt i N₃ ∈ theory D x → le N₂ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) K) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw (windowSelectedProduct natEulerTable G N₀ N₁ z) (K * width X Y M₁) *
          pw (windowSelectedProduct natEulerTable G N₂ N₃ z) (K * width X Y M₂))
      (remaining B X Y X w) ∈ theory D x := by
  have h3Y : le (two + N₃) (succ Y) ∈ theory D x := by
    ipra_derive [h3M, hM2Y]; exact le_trans h3M (Order.succ_le_succ hM2Y)
  have h01' : le (two + N₀) (two + N₁) ∈ theory D x := by ipra_derive [h01]; exact add_le_add_left two h01
  have h12' : le (two + N₁) (two + N₂) ∈ theory D x := by ipra_derive [h12]; exact add_le_add_left two h12
  have h23' : le (two + N₂) (two + N₃) ∈ theory D x := by ipra_derive [h23]; exact add_le_add_left two h23
  have h1Y : le (two + N₁) (succ Y) ∈ theory D x := by
    ipra_derive [h12', h23', h3Y]; exact le_trans h12' (le_trans h23' h3Y)
  have hw1 := natEuler_window_pow_le_windowRemaining G B (Y := Y) hx h01 h1M
    (fun j hj _ => hB_pos j (by ipra_derive [hj, h1Y]; exact lt_of_lt_of_le hj h1Y)) hB_sel1
  have hw2 := natEuler_window_pow_le_windowRemaining G B (Y := Y) hx h23 h3M
    (fun j hj _ => hB_pos j (by ipra_derive [hj, h3Y]; exact lt_of_lt_of_le hj h3Y)) hB_sel2
  have hpair := windowRemaining_disjoint_pair_le_remaining B (X := X) (Y := Y) h01' h12' h23' h3Y hB_pos
  ipra_derive [hw1, hw2, hpair]
  exact le_trans (Common.mul_le_mul hw1 hw2) hpair

/-- **Disjoint pair exact degree-canceling bound**: combines two disjoint
complementary doubling windows on `natEulerTable` into a single additive-exponent
lower bound on `remaining B X Y X w` with exact `2 · m` cancellation. -/
theorem natEuler_disjoint_pair_doubling_le_remaining_exact {D : PRAModel} {x : D.V}
    {H S G B : PTm 2}
    {X Y N₀ N₁ N₂ N₃ M₁ M₂ z w m X₁ X₂ E₁ E₂ L₀ L₁ L₂ L₃ A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : PTm 1}
    (hx : le one X ∈ theory D x)
    (h01 : le N₀ N₁ ∈ theory D x) (h12 : le N₁ N₂ ∈ theory D x) (h23 : le N₂ N₃ ∈ theory D x)
    (h1M : le (two + N₁) (succ M₁) ∈ theory D x) (h3M : le (two + N₃) (succ M₂) ∈ theory D x)
    (hM2Y : le M₂ Y ∈ theory D x)
    (hX₁ : le one X₁ ∈ theory D x) (hX₂ : le one X₂ ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
    (hL₂ : le one L₂ ∈ theory D x) (hL₃ : le one L₃ ∈ theory D x)
    (hC1_pos : le one (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) ∈ theory D x)
    (hdoub1 : le (two * (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀)) L₁ ∈ theory D x)
    (hC2_pos : le one (A₃ * A₃ * B₂ * B₂ * A₂ * B₃ * L₂) ∈ theory D x)
    (hdoub2 : le (two * (A₃ * A₃ * B₂ * B₂ * A₂ * B₃ * L₂)) L₃ ∈ theory D x)
    (h_large1 : le (two * X₁) (succ N₀) ∈ theory D x)
    (h_dyadic1 : le (pw two E₁) (two + N₀) ∈ theory D x)
    (h_large2 : le (two * X₂) (succ N₂) ∈ theory D x)
    (h_dyadic2 : le (pw two E₂) (two + N₂) ∈ theory D x)
    (cover1 : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z)
    (cover2 : ∀ i, lt i N₃ ∈ theory D x → le N₂ i ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z)
    (low_H₁ : le (L₁ * pw (denominator natEulerTable N₁ z) m)
      (A₁ * pw (weight natEulerTable H N₁ z) m) ∈ theory D x)
    (up_H₀ : le (pw (weight natEulerTable H N₀ z) m)
      (B₀ * L₀ * pw (denominator natEulerTable N₀ z) m) ∈ theory D x)
    (up_S₁ : le (pw (weight natEulerTable S N₁ z) (two * m))
      (B₁ * L₁ * pw (denominator natEulerTable N₁ z) (two * m)) ∈ theory D x)
    (low_S₀ : le (L₀ * pw (denominator natEulerTable N₀ z) (two * m))
      (A₀ * pw (weight natEulerTable S N₀ z) (two * m)) ∈ theory D x)
    (low_H₃ : le (L₃ * pw (denominator natEulerTable N₃ z) m)
      (A₃ * pw (weight natEulerTable H N₃ z) m) ∈ theory D x)
    (up_H₂ : le (pw (weight natEulerTable H N₂ z) m)
      (B₂ * L₂ * pw (denominator natEulerTable N₂ z) m) ∈ theory D x)
    (up_S₃ : le (pw (weight natEulerTable S N₃ z) (two * m))
      (B₃ * L₃ * pw (denominator natEulerTable N₃ z) (two * m)) ∈ theory D x)
    (low_S₂ : le (L₂ * pw (denominator natEulerTable N₂ z) (two * m))
      (A₂ * pw (weight natEulerTable S N₂ z) (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel1 : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x)
    (hB_sel2 : ∀ i, lt i N₃ ∈ theory D x → le N₂ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (X₁ * E₁ * width X Y M₁ + X₂ * E₂ * width X Y M₂))
      (remaining B X Y X w) ∈ theory D x := by
  have hd1 := complementary_window_doubling_product_lower natEulerTable h01 hX₁ hL₀ hL₁ hC1_pos hdoub1
    (fun i _ hge => by ipra_derive [h_large1, hge]; exact large_base_natEuler_of_le h_large1 hge)
    (fun i _ hge => by ipra_derive [h_dyadic1, hge]; exact dyadic_floor_natEuler_of_le h_dyadic1 hge)
    cover1 low_H₁ up_H₀ up_S₁ low_S₀
  have hd2 := complementary_window_doubling_product_lower natEulerTable h23 hX₂ hL₂ hL₃ hC2_pos hdoub2
    (fun i _ hge => by ipra_derive [h_large2, hge]; exact large_base_natEuler_of_le h_large2 hge)
    (fun i _ hge => by ipra_derive [h_dyadic2, hge]; exact dyadic_floor_natEuler_of_le h_dyadic2 hge)
    cover2 low_H₃ up_H₂ up_S₃ low_S₂
  have hpair := natEuler_disjoint_pair_pow_le_remaining G B (K := two * m)
    hx h01 h12 h23 h1M h3M hM2Y hB_pos hB_sel1 hB_sel2
  ipra_derive [hd1, hd2, hpair]
  let Q₁ := windowSelectedProduct natEulerTable G N₀ N₁ z
  let Q₂ := windowSelectedProduct natEulerTable G N₂ N₃ z
  let W₁ := width X Y M₁
  let W₂ := width X Y M₂
  have h1 := le_congr
    (show [le (pw two (X₁ * E₁)) (pw Q₁ (two * m)), le (pw two (X₂ * E₂)) (pw Q₂ (two * m)),
        le (pw Q₁ (two * m * W₁) * pw Q₂ (two * m * W₂)) (remaining B X Y X w)] ⊢[PRAAx]
      pw (pw two (X₁ * E₁)) W₁ ≐ pw two (X₁ * E₁ * W₁) by ipra_pow_eq)
    (show [le (pw two (X₁ * E₁)) (pw Q₁ (two * m)), le (pw two (X₂ * E₂)) (pw Q₂ (two * m)),
        le (pw Q₁ (two * m * W₁) * pw Q₂ (two * m * W₂)) (remaining B X Y X w)] ⊢[PRAAx]
      pw (pw Q₁ (two * m)) W₁ ≐ pw Q₁ (two * m * W₁) by ipra_pow_eq)
    (pw_le_pw W₁ hd1)
  have h2 := le_congr
    (show [le (pw two (X₁ * E₁)) (pw Q₁ (two * m)), le (pw two (X₂ * E₂)) (pw Q₂ (two * m)),
        le (pw Q₁ (two * m * W₁) * pw Q₂ (two * m * W₂)) (remaining B X Y X w)] ⊢[PRAAx]
      pw (pw two (X₂ * E₂)) W₂ ≐ pw two (X₂ * E₂ * W₂) by ipra_pow_eq)
    (show [le (pw two (X₁ * E₁)) (pw Q₁ (two * m)), le (pw two (X₂ * E₂)) (pw Q₂ (two * m)),
        le (pw Q₁ (two * m * W₁) * pw Q₂ (two * m * W₂)) (remaining B X Y X w)] ⊢[PRAAx]
      pw (pw Q₂ (two * m)) W₂ ≐ pw Q₂ (two * m * W₂) by ipra_pow_eq)
    (pw_le_pw W₂ hd2)
  exact le_trans (le_congr (pw_add two (X₁ * E₁ * W₁) (X₂ * E₂ * W₂)).eqSymm (.eqRefl _)
    (Common.mul_le_mul h1 h2)) hpair

/-- Layer-product form of `natEuler_disjoint_pair_doubling_le_remaining_exact`. -/
theorem natEuler_disjoint_pair_doubling_le_layers_exact {D : PRAModel} {x : D.V}
    {H S G B : PTm 2}
    {X Y N₀ N₁ N₂ N₃ M₁ M₂ z w m X₁ X₂ E₁ E₂ L₀ L₁ L₂ L₃ A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (h01 : le N₀ N₁ ∈ theory D x) (h12 : le N₁ N₂ ∈ theory D x) (h23 : le N₂ N₃ ∈ theory D x)
    (h1M : le (two + N₁) (succ M₁) ∈ theory D x) (h3M : le (two + N₃) (succ M₂) ∈ theory D x)
    (hM2Y : le M₂ Y ∈ theory D x)
    (hX₁ : le one X₁ ∈ theory D x) (hX₂ : le one X₂ ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
    (hL₂ : le one L₂ ∈ theory D x) (hL₃ : le one L₃ ∈ theory D x)
    (hC1_pos : le one (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) ∈ theory D x)
    (hdoub1 : le (two * (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀)) L₁ ∈ theory D x)
    (hC2_pos : le one (A₃ * A₃ * B₂ * B₂ * A₂ * B₃ * L₂) ∈ theory D x)
    (hdoub2 : le (two * (A₃ * A₃ * B₂ * B₂ * A₂ * B₃ * L₂)) L₃ ∈ theory D x)
    (h_large1 : le (two * X₁) (succ N₀) ∈ theory D x)
    (h_dyadic1 : le (pw two E₁) (two + N₀) ∈ theory D x)
    (h_large2 : le (two * X₂) (succ N₂) ∈ theory D x)
    (h_dyadic2 : le (pw two E₂) (two + N₂) ∈ theory D x)
    (cover1 : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z)
    (cover2 : ∀ i, lt i N₃ ∈ theory D x → le N₂ i ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z)
    (low_H₁ : le (L₁ * pw (denominator natEulerTable N₁ z) m)
      (A₁ * pw (weight natEulerTable H N₁ z) m) ∈ theory D x)
    (up_H₀ : le (pw (weight natEulerTable H N₀ z) m)
      (B₀ * L₀ * pw (denominator natEulerTable N₀ z) m) ∈ theory D x)
    (up_S₁ : le (pw (weight natEulerTable S N₁ z) (two * m))
      (B₁ * L₁ * pw (denominator natEulerTable N₁ z) (two * m)) ∈ theory D x)
    (low_S₀ : le (L₀ * pw (denominator natEulerTable N₀ z) (two * m))
      (A₀ * pw (weight natEulerTable S N₀ z) (two * m)) ∈ theory D x)
    (low_H₃ : le (L₃ * pw (denominator natEulerTable N₃ z) m)
      (A₃ * pw (weight natEulerTable H N₃ z) m) ∈ theory D x)
    (up_H₂ : le (pw (weight natEulerTable H N₂ z) m)
      (B₂ * L₂ * pw (denominator natEulerTable N₂ z) m) ∈ theory D x)
    (up_S₃ : le (pw (weight natEulerTable S N₃ z) (two * m))
      (B₃ * L₃ * pw (denominator natEulerTable N₃ z) (two * m)) ∈ theory D x)
    (low_S₂ : le (L₂ * pw (denominator natEulerTable N₂ z) (two * m))
      (A₂ * pw (weight natEulerTable S N₂ z) (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel1 : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x)
    (hB_sel2 : ∀ i, lt i N₃ ∈ theory D x → le N₂ i ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (X₁ * E₁ * width X Y M₁ + X₂ * E₂ * width X Y M₂))
      (ap2 (prodF (layer B)) (monus Y X) (layerInput X Y w)) ∈ theory D x := by
  have hrem := natEuler_disjoint_pair_doubling_le_remaining_exact hx h01 h12 h23 h1M h3M hM2Y
    hX₁ hX₂ hL₀ hL₁ hL₂ hL₃ hC1_pos hdoub1 hC2_pos hdoub2 h_large1 h_dyadic1 h_large2 h_dyadic2
    cover1 cover2 low_H₁ up_H₀ up_S₁ low_S₀ low_H₃ up_H₂ up_S₃ low_S₂ hB_pos hB_sel1 hB_sel2
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (product_layers B X Y w hx hxy) hrem

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
