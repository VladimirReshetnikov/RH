import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SplitPrimeEstimates
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SurfaceScaledLabelEstimate

/-! # Lower bounds on complementary and inert Euler subproducts

When a selected family `H` (e.g., primes completely split in a base field) is
covered by a subfamily `S` (e.g., primes splitting further in a quadratic
extension) and a complementary family `G` (`H \ S ⊆ G`), combining a lower
bound on `H` with an upper bound on `S` yields an unconditional lower bound on
the Euler product of `G`, both on prefixes `[0, N)` and on arbitrary windows
`[N₀, N₁)`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory mem_neg_iff)
open ModelCompleteness (PRAModel)
open WeightedSelection (base factor denominator weight selected product_le product_pair_le
  denominator_le positive)

/-- Pointwise covering inequality: if `H` selects `i` only when `S` or `G` does,
then `factor H * base ≤ factor S * factor G`. -/
theorem factor_cover_le {D : PRAModel} {x : D.V} (U : PTm 2) {H S G : PTm 2} {i z : PTm 1}
    (h : selected D x H i z → selected D x S i z ∨ selected D x G i z) :
    le (inst2 (WeightedSelection.factor U H) i z * inst2 (base U) i z)
      (inst2 (WeightedSelection.factor U S) i z * inst2 (WeightedSelection.factor U G) i z) ∈
      theory D x := by
  simp only [WeightedSelection.factor, inst2, PTm.subst_add, subst_eqb, ConciseIPRA.PTm.subst_zero]
  unfold selected at h
  have hle_S : le (inst2 (base U) i z)
      (inst2 (base U) i z + eqb (inst2 S i z) zero) ∈ theory D x :=
    GeneratedModels.of_derivation .nil (le_add_right _ _)
  have hle_G : le (inst2 (base U) i z)
      (inst2 (base U) i z + eqb (inst2 G i z) zero) ∈ theory D x :=
    GeneratedModels.of_derivation .nil (le_add_right _ _)
  by_cases hh : (inst2 H i z ≐ zero) ∈ theory D x
  · rcases h hh with hs | hg
    · ipra_derive [hh, hs, hle_G]
      have hH_eq : _ ⊢[PRAAx] inst2 (base U) i z + eqb (inst2 H i z) zero ≐
          inst2 (base U) i z + one := congrAdd (.eqRefl _) (eqb_of_eq hh)
      have hS_eq : _ ⊢[PRAAx] inst2 (base U) i z + eqb (inst2 S i z) zero ≐
          inst2 (base U) i z + one := congrAdd (.eqRefl _) (eqb_of_eq hs)
      exact le_congr (congrMul hH_eq.eqSymm (.eqRefl _)) (congrMul hS_eq.eqSymm (.eqRefl _))
        (Common.mul_le_mul (le_refl _) hle_G)
    · ipra_derive [hh, hg, hle_S]
      have hH_eq : _ ⊢[PRAAx] inst2 (base U) i z + eqb (inst2 H i z) zero ≐
          inst2 (base U) i z + one := congrAdd (.eqRefl _) (eqb_of_eq hh)
      have hG_eq : _ ⊢[PRAAx] inst2 (base U) i z + eqb (inst2 G i z) zero ≐
          inst2 (base U) i z + one := congrAdd (.eqRefl _) (eqb_of_eq hg)
      exact le_congr ((congrMul hH_eq (.eqRefl _)).eqTrans (mul_comm _ _)).eqSymm
        (congrMul (.eqRefl _) hG_eq.eqSymm)
        (Common.mul_le_mul hle_S (le_refl _))
  · ipra_derive [miss := mem_neg_iff.mpr hh, hle_S, hle_G]
    have hH_eq : _ ⊢[PRAAx] inst2 (base U) i z + eqb (inst2 H i z) zero ≐
        inst2 (base U) i z :=
      (congrAdd (.eqRefl _) (eqb_of_ne miss)).eqTrans (add_zero _)
    exact le_congr (congrMul hH_eq.eqSymm (.eqRefl _)) (.eqRefl _)
      (Common.mul_le_mul hle_S hle_G)

/-- Prefix covering inequality: `weight H * denominator ≤ weight S * weight G`. -/
theorem weight_cover_le {D : PRAModel} {x : D.V} (U : PTm 2) {H S G : PTm 2} {N z : PTm 1}
    (cover : ∀ i, lt i N ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z) :
    le (weight U H N z * denominator U N z) (weight U S N z * weight U G N z) ∈ theory D x :=
  product_pair_le fun i hi => factor_cover_le U (cover i hi)

-- ============================================================================
-- Section 1: Window Euler denominators and weights on [N₀, N₁)
-- ============================================================================

/-- Product of `base U` over the index window `[N₀, N₁)`. -/
def windowDenominator (U : PTm 2) (N₀ N₁ z : PTm 1) : PTm 1 :=
  ap2 (prodF (offB (base U))) (monus N₁ N₀) (pairT N₀ z)

/-- Product of `factor U F` over the index window `[N₀, N₁)`. -/
def windowWeight (U F : PTm 2) (N₀ N₁ z : PTm 1) : PTm 1 :=
  ap2 (prodF (offB (WeightedSelection.factor U F))) (monus N₁ N₀) (pairT N₀ z)

theorem denominator_split {D : PRAModel} {x : D.V} (U : PTm 2) {N₀ N₁ z : PTm 1}
    (cut : le N₀ N₁ ∈ theory D x) :
    (denominator U N₁ z ≐ denominator U N₀ z * windowDenominator U N₀ N₁ z) ∈ theory D x := by
  ipra_derive [cut]
  exact prod_split_of_le (base U) cut

theorem weight_split {D : PRAModel} {x : D.V} (U F : PTm 2) {N₀ N₁ z : PTm 1}
    (cut : le N₀ N₁ ∈ theory D x) :
    (weight U F N₁ z ≐ weight U F N₀ z * windowWeight U F N₀ N₁ z) ∈ theory D x := by
  ipra_derive [cut]
  exact prod_split_of_le (WeightedSelection.factor U F) cut

theorem windowDenominator_pos {D : PRAModel} {x : D.V} (U : PTm 2) (N₀ N₁ z : PTm 1) :
    le one (windowDenominator U N₀ N₁ z) ∈ theory D x := by
  ipra_derive []
  refine prod_one_le_bounded (offB (base U)) (pairT N₀ z) (monus N₁ N₀) ?_
  ipra_enter [_hi]
  refine le_congr (.eqRefl one) (inst2_offB_pair (base U) _ _ _).eqSymm ?_
  simp only [base, inst2, ConciseIPRA.PTm.subst_succ]
  exact Common.one_le_succ _

theorem windowDenominator_le {D : PRAModel} {x : D.V} (U F : PTm 2) (N₀ N₁ z : PTm 1) :
    le (windowDenominator U N₀ N₁ z) (windowWeight U F N₀ N₁ z) ∈ theory D x := by
  apply product_le
  intro j _
  ipra_derive []
  refine le_congr (inst2_offB_pair (base U) j N₀ z).eqSymm
    (inst2_offB_pair (WeightedSelection.factor U F) j N₀ z).eqSymm ?_
  simp only [WeightedSelection.factor, inst2, PTm.subst_add]
  exact le_add_right _ _

/-- Window covering inequality:
`windowWeight H * windowDenominator ≤ windowWeight S * windowWeight G`. -/
theorem windowWeight_cover_le {D : PRAModel} {x : D.V} (U : PTm 2) {H S G : PTm 2}
    {N₀ N₁ z : PTm 1} (cut : le N₀ N₁ ∈ theory D x)
    (cover : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z) :
    le (windowWeight U H N₀ N₁ z * windowDenominator U N₀ N₁ z)
      (windowWeight U S N₀ N₁ z * windowWeight U G N₀ N₁ z) ∈ theory D x := by
  refine product_pair_le fun j hj => ?_
  have hlt : lt (N₀ + j) N₁ ∈ theory D x := by
    ipra_derive [cut, hj]
    exact lt_congr (.eqRefl _) (eq_add_of_le cut).eqSymm
      (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left N₀ hj))
  have hge : le N₀ (N₀ + j) ∈ theory D x := GeneratedModels.of_derivation .nil (le_add_right N₀ j)
  have pt := factor_cover_le U (cover (N₀ + j) hlt hge)
  ipra_derive [pt]
  exact le_congr
    (congrMul (inst2_offB_pair (WeightedSelection.factor U H) j N₀ z).eqSymm
      (inst2_offB_pair (base U) j N₀ z).eqSymm)
    (congrMul (inst2_offB_pair (WeightedSelection.factor U S) j N₀ z).eqSymm
      (inst2_offB_pair (WeightedSelection.factor U G) j N₀ z).eqSymm)
    pt

-- ============================================================================
-- Section 2: Window ratio transfers from prefix bounds
-- ============================================================================

/-- Lower bound on a window weight from a lower bound at `N₁` and an upper bound at `N₀`. -/
theorem window_lower_of_prefix_bounds {D : PRAModel} {x : D.V} (U H : PTm 2)
    {N₀ N₁ z n L₁ A₁ B₀ : PTm 1} (cut : le N₀ N₁ ∈ theory D x)
    (low₁ : le (L₁ * pw (denominator U N₁ z) n) (A₁ * pw (weight U H N₁ z) n) ∈ theory D x)
    (up₀ : le (pw (weight U H N₀ z) n) (B₀ * pw (denominator U N₀ z) n) ∈ theory D x) :
    le (L₁ * pw (windowDenominator U N₀ N₁ z) n)
      ((A₁ * B₀) * pw (windowWeight U H N₀ N₁ z) n) ∈ theory D x := by
  have dsplit := denominator_split (z := z) U cut
  have wsplit := weight_split (z := z) U H cut
  have dpos := positive (D := D) (x := x) U N₀ z
  have wpos := ipra_fact [dpos, dle := denominator_le (D := D) (x := x) U H N₀ z] =>
    le_trans dpos dle
  ipra_derive [low₁, up₀, dsplit, wsplit, dpos, wpos]
  have h1 : _ ⊢[PRAAx]
      le (L₁ * pw (denominator U N₀ z * windowDenominator U N₀ N₁ z) n)
         (A₁ * pw (weight U H N₀ z * windowWeight U H N₀ N₁ z) n) :=
    le_congr
      (congrMul (.eqRefl _) (Combinatorics.BinomialTheorem.congrPw dsplit (.eqRefl _)))
      (congrMul (.eqRefl _) (Combinatorics.BinomialTheorem.congrPw wsplit (.eqRefl _)))
      low₁
  have h1' : _ ⊢[PRAAx]
      le (L₁ * (pw (denominator U N₀ z) n * pw (windowDenominator U N₀ N₁ z) n))
         (A₁ * (pw (weight U H N₀ z) n * pw (windowWeight U H N₀ N₁ z) n)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) h1
  have hprod := Common.mul_le_mul h1' up₀
  have hcancel : _ ⊢[PRAAx]
      le one (pw (denominator U N₀ z) n * pw (weight U H N₀ z) n) :=
    le_congr (one_mul one) (.eqRefl _)
      (Common.mul_le_mul (pw_one_le dpos n) (pw_one_le wpos n))
  exact Common.mul_cancel_le hcancel
    (le_congr (by ipra_ring) (by ipra_ring) hprod)

/-- Upper bound on a window weight from an upper bound at `N₁` and a lower bound at `N₀`. -/
theorem window_upper_of_prefix_bounds {D : PRAModel} {x : D.V} (U S : PTm 2)
    {N₀ N₁ z m L₀ A₀ B₁ : PTm 1} (cut : le N₀ N₁ ∈ theory D x)
    (up₁ : le (pw (weight U S N₁ z) m) (B₁ * pw (denominator U N₁ z) m) ∈ theory D x)
    (low₀ : le (L₀ * pw (denominator U N₀ z) m) (A₀ * pw (weight U S N₀ z) m) ∈ theory D x) :
    le (L₀ * pw (windowWeight U S N₀ N₁ z) m)
      ((A₀ * B₁) * pw (windowDenominator U N₀ N₁ z) m) ∈ theory D x := by
  have dsplit := denominator_split (z := z) U cut
  have wsplit := weight_split (z := z) U S cut
  have dpos := positive (D := D) (x := x) U N₀ z
  have wpos := ipra_fact [dpos, dle := denominator_le (D := D) (x := x) U S N₀ z] =>
    le_trans dpos dle
  ipra_derive [up₁, low₀, dsplit, wsplit, dpos, wpos]
  have h1 : _ ⊢[PRAAx]
      le (pw (weight U S N₀ z * windowWeight U S N₀ N₁ z) m)
         (B₁ * pw (denominator U N₀ z * windowDenominator U N₀ N₁ z) m) :=
    le_congr
      (Combinatorics.BinomialTheorem.congrPw wsplit (.eqRefl _))
      (congrMul (.eqRefl _) (Combinatorics.BinomialTheorem.congrPw dsplit (.eqRefl _)))
      up₁
  have h1' : _ ⊢[PRAAx]
      le (pw (weight U S N₀ z) m * pw (windowWeight U S N₀ N₁ z) m)
         (B₁ * (pw (denominator U N₀ z) m * pw (windowDenominator U N₀ N₁ z) m)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) h1
  have hprod := Common.mul_le_mul h1' low₀
  have hcancel : _ ⊢[PRAAx]
      le one (pw (denominator U N₀ z) m * pw (weight U S N₀ z) m) :=
    le_congr (one_mul one) (.eqRefl _)
      (Common.mul_le_mul (pw_one_le dpos m) (pw_one_le wpos m))
  exact Common.mul_cancel_le hcancel
    (le_congr (by ipra_ring) (by ipra_ring) hprod)

/-- Upper bound on a window weight from an upper bound at `N₁` alone. -/
theorem window_upper_of_top_bound {D : PRAModel} {x : D.V} (U S : PTm 2)
    {N₀ N₁ z m B₁ : PTm 1} (cut : le N₀ N₁ ∈ theory D x)
    (up₁ : le (pw (weight U S N₁ z) m) (B₁ * pw (denominator U N₁ z) m) ∈ theory D x) :
    le (pw (windowWeight U S N₀ N₁ z) m) (B₁ * pw (windowDenominator U N₀ N₁ z) m) ∈ theory D x := by
  have low₀ : le (one * pw (denominator U N₀ z) m) (one * pw (weight U S N₀ z) m) ∈ theory D x := by
    ipra_derive [dle := denominator_le (D := D) (x := x) U S N₀ z]
    exact le_congr (one_mul _).eqSymm (one_mul _).eqSymm (pw_le_pw m dle)
  have raw := window_upper_of_prefix_bounds U S cut up₁ low₀
  ipra_derive [raw]
  exact le_congr (one_mul _) (congrMul (one_mul _) (.eqRefl _)) raw

-- ============================================================================
-- Section 3: Complementary / inert Euler lower bounds
-- ============================================================================

/-- Prefix complementary lower bound: if `H ⊆ S ∪ G`, `(weight H / den)^n ≥ L / A`,
and `(weight S / den)^(2n) ≤ B * L`, then `(weight G / den)^(2n) ≥ L / (A^2 * B)`. -/
theorem complementary_prefix_lower {D : PRAModel} {x : D.V} (U : PTm 2) {H S G : PTm 2}
    {N z n L A B : PTm 1} (hL : le one L ∈ theory D x)
    (cover : ∀ i, lt i N ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z)
    (low_H : le (L * pw (denominator U N z) n) (A * pw (weight U H N z) n) ∈ theory D x)
    (up_S : le (pw (weight U S N z) (two * n))
      (B * L * pw (denominator U N z) (two * n)) ∈ theory D x) :
    le (L * pw (denominator U N z) (two * n))
      ((A * A * B) * pw (weight U G N z) (two * n)) ∈ theory D x := by
  have cov := weight_cover_le U cover
  have dpos := positive (D := D) (x := x) U N z
  have wHpos := ipra_fact [dpos, dle := denominator_le (D := D) (x := x) U H N z] =>
    le_trans dpos dle
  have wSpos := ipra_fact [dpos, dle := denominator_le (D := D) (x := x) U S N z] =>
    le_trans dpos dle
  ipra_derive [hL, cov, low_H, up_S, dpos, wHpos, wSpos]
  have hsq : _ ⊢[PRAAx]
      le (L * L * pw (denominator U N z) (two * n))
         (A * A * pw (weight U H N z) (two * n)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw two low_H)
  have hcov : _ ⊢[PRAAx]
      le (pw (weight U H N z) (two * n) * pw (denominator U N z) (two * n))
         (pw (weight U S N z) (two * n) * pw (weight U G N z) (two * n)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (two * n) cov)
  have hprod := Common.mul_le_mul (Common.mul_le_mul hsq hcov) up_S
  have hc1 : _ ⊢[PRAAx] le one (L * pw (weight U H N z) (two * n)) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hL (pw_one_le wHpos (two * n)))
  have hc2 : _ ⊢[PRAAx] le one (pw (weight U S N z) (two * n) * pw (denominator U N z) (two * n)) :=
    le_congr (one_mul one) (.eqRefl _)
      (Common.mul_le_mul (pw_one_le wSpos (two * n)) (pw_one_le dpos (two * n)))
  have hcancel : _ ⊢[PRAAx]
      le one ((L * pw (weight U H N z) (two * n)) *
        (pw (weight U S N z) (two * n) * pw (denominator U N z) (two * n))) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hc1 hc2)
  exact Common.mul_cancel_le hcancel
    (le_congr (by ipra_ring) (by ipra_ring) hprod)

/-- Window complementary lower bound: combines prefix bounds on `H` and `S` at
`N₀ ≤ N₁` with a covering `H ⊆ S ∪ G` on `[N₀, N₁)` to bound `windowWeight G`
from below. -/
theorem complementary_window_lower {D : PRAModel} {x : D.V} (U : PTm 2) {H S G : PTm 2}
    {N₀ N₁ z n L₀ L₁ A₀ A₁ B₀ B₁ : PTm 1} (cut : le N₀ N₁ ∈ theory D x)
    (hL₀ : le one L₀ ∈ theory D x) (hL₁ : le one L₁ ∈ theory D x)
    (cover : ∀ i, lt i N₁ ∈ theory D x → le N₀ i ∈ theory D x →
      selected D x H i z → selected D x S i z ∨ selected D x G i z)
    (low_H₁ : le (L₁ * pw (denominator U N₁ z) n) (A₁ * pw (weight U H N₁ z) n) ∈ theory D x)
    (up_H₀ : le (pw (weight U H N₀ z) n) (B₀ * L₀ * pw (denominator U N₀ z) n) ∈ theory D x)
    (up_S₁ : le (pw (weight U S N₁ z) (two * n))
      (B₁ * L₁ * pw (denominator U N₁ z) (two * n)) ∈ theory D x)
    (low_S₀ : le (L₀ * pw (denominator U N₀ z) (two * n))
      (A₀ * pw (weight U S N₀ z) (two * n)) ∈ theory D x) :
    le (L₁ * pw (windowDenominator U N₀ N₁ z) (two * n))
      ((A₁ * A₁ * B₀ * B₀ * A₀ * B₁ * L₀) * pw (windowWeight U G N₀ N₁ z) (two * n)) ∈
      theory D x := by
  have wH := window_lower_of_prefix_bounds U H cut low_H₁ up_H₀
  have wS := window_upper_of_prefix_bounds U S cut up_S₁ low_S₀
  have cov := windowWeight_cover_le U cut cover
  have dpos := windowDenominator_pos (D := D) (x := x) U N₀ N₁ z
  have wHpos := ipra_fact [dpos, dle := windowDenominator_le (D := D) (x := x) U H N₀ N₁ z] =>
    le_trans dpos dle
  have wSpos := ipra_fact [dpos, dle := windowDenominator_le (D := D) (x := x) U S N₀ N₁ z] =>
    le_trans dpos dle
  ipra_derive [hL₀, hL₁, wH, wS, cov, dpos, wHpos, wSpos]
  have hsq : _ ⊢[PRAAx]
      le (L₁ * L₁ * pw (windowDenominator U N₀ N₁ z) (two * n))
         ((A₁ * (B₀ * L₀)) * (A₁ * (B₀ * L₀)) * pw (windowWeight U H N₀ N₁ z) (two * n)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw two wH)
  have hcov : _ ⊢[PRAAx]
      le (pw (windowWeight U H N₀ N₁ z) (two * n) *
          pw (windowDenominator U N₀ N₁ z) (two * n))
         (pw (windowWeight U S N₀ N₁ z) (two * n) *
          pw (windowWeight U G N₀ N₁ z) (two * n)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (two * n) cov)
  have hprod := Common.mul_le_mul (Common.mul_le_mul hsq hcov) wS
  have hc1 : _ ⊢[PRAAx] le one (L₀ * L₁) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hL₀ hL₁)
  have hc2 : _ ⊢[PRAAx] le one (pw (windowWeight U H N₀ N₁ z) (two * n) *
      pw (windowWeight U S N₀ N₁ z) (two * n)) :=
    le_congr (one_mul one) (.eqRefl _)
      (Common.mul_le_mul (pw_one_le wHpos (two * n)) (pw_one_le wSpos (two * n)))
  have hc3 : _ ⊢[PRAAx] le one ((L₀ * L₁) *
      (pw (windowWeight U H N₀ N₁ z) (two * n) * pw (windowWeight U S N₀ N₁ z) (two * n))) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hc1 hc2)
  have hcancel : _ ⊢[PRAAx] le one (((L₀ * L₁) *
      (pw (windowWeight U H N₀ N₁ z) (two * n) * pw (windowWeight U S N₀ N₁ z) (two * n))) *
      pw (windowDenominator U N₀ N₁ z) (two * n)) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hc3 (pw_one_le dpos (two * n)))
  exact Common.mul_cancel_le hcancel
    (le_congr (by ipra_ring) (by ipra_ring) hprod)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
