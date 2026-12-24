import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ComplementaryWindowPrimeCount

/-! # Prime-product lower bounds from complementary Euler windows

Eliminates `windowSelectedCount` from `ComplementaryWindowPrimeCount` using a
dyadic floor `2^E ≤ succ (base U)` on `[N₀, N₁)`, yielding direct lower bounds
on `windowSelectedProduct U G N₀ N₁ z`, along with positivity and interval
splitting lemmas for `windowSelectedCount` and `windowSelectedProduct`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open WeightedSelection (base denominator weight selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Positivity and interval splitting
-- ============================================================================

/-- Every entry of `selectedPrimeFactor U F` is at least `1`. -/
theorem selectedPrimeFactor_pos (U F : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 (selectedPrimeFactor U F) i z) := by
  simp only [selectedPrimeFactor, inst2, PTm.subst_add,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact le_add_right one _

/-- The window product of `selectedPrimeFactor U F` is at least `1` in any context. -/
theorem windowSelectedProduct_pos_gen (U F : PTm 2) (N₀ N₁ z : PTm n) :
    Γ ⊢[PRAAx] le one (ap2 (prodF (offB (selectedPrimeFactor U F))) (monus N₁ N₀) (pairT N₀ z)) := by
  refine prod_one_le_bounded (offB (selectedPrimeFactor U F)) (pairT N₀ z) (monus N₁ N₀) ?_
  ipra_enter [_hi]
  exact le_congr (.eqRefl one)
    (inst2_offB_pair (selectedPrimeFactor U F) (var 0) (Syn.shift N₀) (Syn.shift z)).eqSymm
    (selectedPrimeFactor_pos U F (Syn.shift N₀ + var 0) (Syn.shift z))

/-- Model-point form of `windowSelectedProduct_pos_gen`. -/
theorem windowSelectedProduct_pos {D : PRAModel} {x : D.V} (U F : PTm 2) (N₀ N₁ z : PTm 1) :
    le one (windowSelectedProduct U F N₀ N₁ z) ∈ theory D x :=
  of_derivation .nil (windowSelectedProduct_pos_gen U F N₀ N₁ z)

/-- Interval additivity of `windowSelectedCount` for `N₀ ≤ N₁ ≤ N₂`. -/
theorem windowSelectedCount_split {D : PRAModel} {x : D.V} (F : PTm 2) {N₀ N₁ N₂ z : PTm 1}
    (h01 : le N₀ N₁ ∈ theory D x) (h12 : le N₁ N₂ ∈ theory D x) :
    (windowSelectedCount F N₀ N₂ z ≐
      windowSelectedCount F N₀ N₁ z + windowSelectedCount F N₁ N₂ z) ∈ theory D x := by
  ipra_derive [h01, h12]
  have h02 := le_trans h01 h12
  have s02 := SumTactics.sum_split_of_le (selectedBit F) (x := z) h02
  have s01 := SumTactics.sum_split_of_le (selectedBit F) (x := z) h01
  have s12 := SumTactics.sum_split_of_le (selectedBit F) (x := z) h12
  have heq := s02.eqSymm.eqTrans (s12.eqTrans
    ((congrAdd s01 (.eqRefl _)).eqTrans (add_assoc _ _ _)))
  exact add_left_cancel heq

/-- Interval multiplicativity of `windowSelectedProduct` for `N₀ ≤ N₁ ≤ N₂`. -/
theorem windowSelectedProduct_split {D : PRAModel} {x : D.V} (U F : PTm 2) {N₀ N₁ N₂ z : PTm 1}
    (h01 : le N₀ N₁ ∈ theory D x) (h12 : le N₁ N₂ ∈ theory D x) :
    (windowSelectedProduct U F N₀ N₂ z ≐
      windowSelectedProduct U F N₀ N₁ z * windowSelectedProduct U F N₁ N₂ z) ∈ theory D x := by
  have hpos : le one (ap2 (prodF (selectedPrimeFactor U F)) N₀ z) ∈ theory D x :=
    of_derivation .nil (prod_one_le_bounded (selectedPrimeFactor U F) z N₀ (by
      ipra_enter [_hi]
      exact selectedPrimeFactor_pos U F (var 0) (Syn.shift z)))
  ipra_derive [h01, h12, hpos]
  have h02 := le_trans h01 h12
  have p02 := prod_split_of_le (selectedPrimeFactor U F) (x := z) h02
  have p01 := prod_split_of_le (selectedPrimeFactor U F) (x := z) h01
  have p12 := prod_split_of_le (selectedPrimeFactor U F) (x := z) h12
  have heq := p02.eqSymm.eqTrans (p12.eqTrans
    ((congrMul p01 (.eqRefl _)).eqTrans (mul_assoc _ _ _)))
  exact Common.mul_cancel_eq (Common.pos_of_one_le hpos) heq

-- ============================================================================
-- Section 2: Dyadic floor conversion and eliminated-count product bounds
-- ============================================================================

/-- If `2^E ≤ succ (base U)` on `[N₀, N₁)`, then
`2^{E · (k · windowSelectedCount G)} ≤ (windowSelectedProduct U G)^k`. -/
theorem two_pow_count_le_windowSelectedProduct_pow {D : PRAModel} {x : D.V} (U G : PTm 2)
    {N₀ N₁ z E k : PTm 1} (cut : le N₀ N₁ ∈ theory D x)
    (dyadic_floor : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      le (pw two E) (succ (inst2 (base U) i z)) ∈ theory D x) :
    le (pw two (E * (k * windowSelectedCount G N₀ N₁ z)))
      (pw (windowSelectedProduct U G N₀ N₁ z) k) ∈ theory D x := by
  have hprod := pow_count_le_windowSelectedProduct (D := D) (x := x) U G cut dyadic_floor
  ipra_derive [hprod]
  have hpow := pw_le_pw k hprod
  exact le_congr (by ipra_pow_eq) (.eqRefl _) hpow

/-- All-range eliminated-count prime-product lower bound:
`L₁^E ≤ (A₁² · B₀² · A₀ · B₁ · L₀)^E · (windowSelectedProduct U G)^{2m}`. -/
theorem complementary_window_product_lower {D : PRAModel} {x : D.V} (U : PTm 2) {H S G : PTm 2}
    {N₀ N₁ z m E L₀ L₁ A₀ A₁ B₀ B₁ : PTm 1} (cut : le N₀ N₁ ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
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
    le (pw L₁ E)
      (pw (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) E *
        pw (windowSelectedProduct U G N₀ N₁ z) (two * m)) ∈ theory D x := by
  have hcnt := complementary_window_count_lower U cut hL₀ hL₁ cover low_H₁ up_H₀ up_S₁ low_S₀
  have hprod := two_pow_count_le_windowSelectedProduct_pow (D := D) (x := x) U G (k := two * m)
    cut dyadic_floor
  ipra_derive [hcnt, hprod]
  let C := A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀
  have hpow := le_congr (.eqRefl (pw L₁ E))
    (show [le L₁ (C * pw two (two * m * windowSelectedCount G N₀ N₁ z)),
        le (pw two (E * (two * m * windowSelectedCount G N₀ N₁ z)))
          (pw (windowSelectedProduct U G N₀ N₁ z) (two * m))] ⊢[PRAAx]
      pw (C * pw two (two * m * windowSelectedCount G N₀ N₁ z)) E ≐
        pw C E * pw two (E * (two * m * windowSelectedCount G N₀ N₁ z)) by ipra_pow_eq)
    (pw_le_pw E hcnt)
  exact le_trans hpow (mul_le_mul_left (pw C E) hprod)

/-- Sharp large-base eliminated-count prime-product lower bound:
`L₁^{X·E} ≤ (A₁² · B₀² · A₀ · B₁ · L₀)^{X·E} · (windowSelectedProduct U G)^{2m}`. -/
theorem complementary_window_sharp_product_lower {D : PRAModel} {x : D.V} (U : PTm 2)
    {H S G : PTm 2} {N₀ N₁ z m X E L₀ L₁ A₀ A₁ B₀ B₁ : PTm 1}
    (cut : le N₀ N₁ ∈ theory D x) (hX : le one X ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
    (large_base : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      le (two * X) (inst2 (base U) i z) ∈ theory D x)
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
    le (pw L₁ (X * E))
      (pw (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) (X * E) *
        pw (windowSelectedProduct U G N₀ N₁ z) (two * m)) ∈ theory D x := by
  have hcnt := complementary_window_sharp_count_lower U cut hX hL₀ hL₁ large_base cover
    low_H₁ up_H₀ up_S₁ low_S₀
  have hprod := two_pow_count_le_windowSelectedProduct_pow (D := D) (x := x) U G (k := two * m)
    cut dyadic_floor
  ipra_derive [hcnt, hprod]
  let C := A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀
  have hpow := le_congr
    (show [le (pw L₁ X) (pw C X * pw two (two * m * windowSelectedCount G N₀ N₁ z)),
        le (pw two (E * (two * m * windowSelectedCount G N₀ N₁ z)))
          (pw (windowSelectedProduct U G N₀ N₁ z) (two * m))] ⊢[PRAAx]
      pw (pw L₁ X) E ≐ pw L₁ (X * E) by ipra_pow_eq)
    (show [le (pw L₁ X) (pw C X * pw two (two * m * windowSelectedCount G N₀ N₁ z)),
        le (pw two (E * (two * m * windowSelectedCount G N₀ N₁ z)))
          (pw (windowSelectedProduct U G N₀ N₁ z) (two * m))] ⊢[PRAAx]
      pw (pw C X * pw two (two * m * windowSelectedCount G N₀ N₁ z)) E ≐
        pw C (X * E) * pw two (E * (two * m * windowSelectedCount G N₀ N₁ z)) by ipra_pow_eq)
    (pw_le_pw E hcnt)
  exact le_trans hpow (mul_le_mul_left (pw C (X * E)) hprod)

/-- Error-canceled doubling form: if `2 · C ≤ L₁` with `C = A₁² · B₀² · A₀ · B₁ · L₀ ≥ 1`,
then `2^{X·E} ≤ (windowSelectedProduct U G)^{2m}`. -/
theorem complementary_window_doubling_product_lower {D : PRAModel} {x : D.V} (U : PTm 2)
    {H S G : PTm 2} {N₀ N₁ z m X E L₀ L₁ A₀ A₁ B₀ B₁ : PTm 1}
    (cut : le N₀ N₁ ∈ theory D x) (hX : le one X ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
    (hC_pos : le one (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) ∈ theory D x)
    (hdoub : le (two * (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀)) L₁ ∈ theory D x)
    (large_base : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      le (two * X) (inst2 (base U) i z) ∈ theory D x)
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
    le (pw two (X * E)) (pw (windowSelectedProduct U G N₀ N₁ z) (two * m)) ∈ theory D x := by
  have hmain := complementary_window_sharp_product_lower U cut hX hL₀ hL₁ large_base dyadic_floor
    cover low_H₁ up_H₀ up_S₁ low_S₀
  ipra_derive [hmain, hC_pos, hdoub]
  let C := A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀
  have hleft := le_congr (pw_mul_bases two C (X * E)) (.eqRefl (pw L₁ (X * E)))
    (pw_le_pw (X * E) hdoub)
  have hchain := le_trans hleft hmain
  exact Common.mul_cancel_le (pw_one_le hC_pos (X * E))
    (le_congr (mul_comm _ _) (.eqRefl _) hchain)

/-- Target-power form: if in addition `Y ≤ K · 2^E`, then
`Y^X ≤ K^X · (windowSelectedProduct U G)^{2m}`. -/
theorem complementary_window_target_pow_le_product {D : PRAModel} {x : D.V} (U : PTm 2)
    {H S G : PTm 2} {N₀ N₁ z m X E Y K L₀ L₁ A₀ A₁ B₀ B₁ : PTm 1}
    (cut : le N₀ N₁ ∈ theory D x) (hX : le one X ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
    (hC_pos : le one (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) ∈ theory D x)
    (hdoub : le (two * (A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀)) L₁ ∈ theory D x)
    (hY : le Y (K * pw two E) ∈ theory D x)
    (large_base : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      le (two * X) (inst2 (base U) i z) ∈ theory D x)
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
    le (pw Y X) (pw K X * pw (windowSelectedProduct U G N₀ N₁ z) (two * m)) ∈ theory D x := by
  have h2 := complementary_window_doubling_product_lower U cut hX hL₀ hL₁ hC_pos hdoub
    large_base dyadic_floor cover low_H₁ up_H₀ up_S₁ low_S₀
  ipra_derive [h2, hY]
  have hy_pow := le_congr (.eqRefl (pw Y X))
    (show [le (pw two (X * E)) (pw (windowSelectedProduct U G N₀ N₁ z) (two * m)),
        le Y (K * pw two E)] ⊢[PRAAx]
      pw (K * pw two E) X ≐ pw K X * pw two (X * E) by ipra_pow_eq)
    (pw_le_pw X hY)
  exact le_trans hy_pow (mul_le_mul_left (pw K X) h2)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
