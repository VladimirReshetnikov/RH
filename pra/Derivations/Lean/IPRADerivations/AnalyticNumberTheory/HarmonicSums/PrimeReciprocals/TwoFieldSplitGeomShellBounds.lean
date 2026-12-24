import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SplitPrimeGeomShellBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DyadicAbelReciprocalWindowBounds

/-! # Arbitrary-multiplicity two-field `SplitPrimeEstimates` geometric-shell bounds
and unit-stride dyadic-Abel `weightedProductBound` bridge

Generalizes `SplitPrimeGeomShellBounds` from `m = 1` (`H = natPrimeSelector`) to
arbitrary multiplicity `m ≥ 1` and arbitrary two-field pair `(H, Sel)` (such as
degree-`φ(q)` split primes `p ≡ 1 mod q` and degree-`2φ(q)` split primes
`p ≡ 1 mod q, χ_d(p) = 1`), and provides unit-stride `dyadicEulerSchedule`
wrappers connecting `SplitPrimeEstimates.productTable` and
`DyadicAbelReciprocalWindowBounds.dyadic_abel_unit_mertens_le_projected_prime`
directly to `ReciprocalWindow.weightedProductBound`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted)
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open ReciprocalSquareProduct (admissible)
open ReciprocalWindow (remaining projectedProduct primeOnlyProfile allowance width weightedProductBound)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)
open WeightedSelection (denominator weight selected repeats)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Arbitrary-multiplicity two-field `SplitPrimeEstimates` bounds
-- ============================================================================

/-- Canonical automatic geometric ratio for arbitrary two-field `SplitPrimeEstimates`
lower/upper constants on `(H, m, d_H)` and `(Sel, 2m, d_S)`. -/
def autoTwoFieldGeomRatio {n : ℕ}
    (C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S : PTm n) : PTm n :=
  autoGeomRatio
    (splitLowerConst C_low_S B_low_S d_S)
    (splitLowerConst C_low_H B_low_H d_H)
    (coefficient d_H one Z_H)
    (coefficient d_S one Z_S)

theorem autoTwoFieldGeomRatio_ge_two
    {C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S : PTm n}
    (hC_low_S : Γ ⊢[PRAAx] le one C_low_S)
    (hC_low_H : Γ ⊢[PRAAx] le one C_low_H)
    (hd_H : Γ ⊢[PRAAx] le one d_H) (hZ_H : Γ ⊢[PRAAx] le one Z_H)
    (hd_S : Γ ⊢[PRAAx] le one d_S) (hZ_S : Γ ⊢[PRAAx] le one Z_S) :
    Γ ⊢[PRAAx] le two (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S) :=
  autoGeomRatio_ge_two
    (splitLowerConst_ge_one hC_low_S)
    (splitLowerConst_ge_one hC_low_H)
    (coefficient_ge_one hd_H (le_refl one) hZ_H)
    (coefficient_ge_one hd_S (le_refl one) hZ_S)

/-- Zero-`hdoub` geometric-shell bound into `remaining` for arbitrary multiplicity `m`
and two fields `(H, Sel)` supplied via per-shell `SplitPrimeEstimates.productTable`
lower/upper witnesses. -/
theorem geomShell_twoField_splitTables_le_remaining {D : PRAModel} {x : D.V}
    (H Sel G B : PTm 2)
    {X Y E₀ S C_low_S B_low_S d_S C_low_H B_low_H d_H C_up_H Z_H C_up_S Z_S z w m : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hC_low_S : le one C_low_S ∈ theory D x)
    (hC_low_H : le one C_low_H ∈ theory D x)
    (hd_H : le one d_H ∈ theory D x) (hZ_H : le one Z_H ∈ theory D x)
    (hd_H_le : le d_H C_up_H ∈ theory D x) (hz_H : le (num 3 * C_up_H) Z_H ∈ theory D x)
    (hd_S : le one d_S ∈ theory D x) (hZ_S : le one Z_S ∈ theory D x)
    (hd_S_le : le d_S C_up_S ∈ theory D x) (hz_S : le (num 3 * C_up_S) Z_S ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S) S))
      (succ Y) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀
        (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀
          (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S))) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (shell_low_H : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      ∃ (h g W u b : PTm 2) (A F : PTm 3) (I J r E K X_k a_k : PTm 1),
        productTable D x g W u A F I J r E K X_k a_k ∧
        repeats D x g natEulerTable H h I N_k (var 0) z m ∧
        (∀ l, lt l E ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x) ∧
        le (pw two L_k) K ∈ theory D x ∧
        (∀ l, lt l (pw two L_k) ∈ theory D x → le (inst2 u l (var 0)) (C_low_H * succ l) ∈ theory D x) ∧
        le I J ∈ theory D x ∧
        NaturalHistogram.boundedCopies D x b J J (var 0) d_H ∧
        (∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
          admissible D x B_low_H (inst2 b i (var 0)) (inst2 g i (var 0))))
    (shell_up_H : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      let X_k := sieveCutoff one d_H L_k C_up_H Z_H
      ∃ (h g W u : PTm 2) (A F : PTm 3) (I J r K a_k : PTm 1),
        repeats D x g natEulerTable H h I N_k (var 0) z m ∧
        le I J ∈ theory D x ∧
        productTable D x g W u A F I J r (C_up_H * X_k) K X_k a_k ∧
        (∀ t, lt t I ∈ theory D x →
          (Primes.prime (succ (succ (inst2 g t (var 0)))) ⋏
            le (succ (succ (inst2 g t (var 0)))) (pw two L_k)) ∈ theory D x) ∧
        (∀ t, lt t J ∈ theory D x → le (succ (succ (inst2 g t (var 0)))) X_k ∈ theory D x) ∧
        (∀ b, lt b X_k ∈ theory D x → le (count g J (var 0) b) d_H ∈ theory D x) ∧
        sorted D x u (C_up_H * X_k) ∧
        (∀ l, lt l (C_up_H * X_k) ∈ theory D x →
          le one (inst2 u l (var 0)) ∈ theory D x ∧
            lt l (C_up_H * inst2 u l (var 0)) ∈ theory D x))
    (shell_up_S : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      let X_k := sieveCutoff one d_S L_k C_up_S Z_S
      ∃ (h g W u : PTm 2) (A F : PTm 3) (I J r K a_k : PTm 1),
        repeats D x g natEulerTable Sel h I N_k (var 0) z (two * m) ∧
        le I J ∈ theory D x ∧
        productTable D x g W u A F I J r (C_up_S * X_k) K X_k a_k ∧
        (∀ t, lt t I ∈ theory D x →
          (Primes.prime (succ (succ (inst2 g t (var 0)))) ⋏
            le (succ (succ (inst2 g t (var 0)))) (pw two L_k)) ∈ theory D x) ∧
        (∀ t, lt t J ∈ theory D x → le (succ (succ (inst2 g t (var 0)))) X_k ∈ theory D x) ∧
        (∀ b, lt b X_k ∈ theory D x → le (count g J (var 0) b) d_S ∈ theory D x) ∧
        sorted D x u (C_up_S * X_k) ∧
        (∀ l, lt l (C_up_S * X_k) ∈ theory D x →
          le one (inst2 u l (var 0)) ∈ theory D x ∧
            lt l (C_up_S * inst2 u l (var 0)) ∈ theory D x))
    (shell_low_S : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      ∃ (h g W u b : PTm 2) (A F : PTm 3) (I J r E K X_k a_k : PTm 1),
        productTable D x g W u A F I J r E K X_k a_k ∧
        repeats D x g natEulerTable Sel h I N_k (var 0) z (two * m) ∧
        (∀ l, lt l E ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x) ∧
        le (pw two L_k) K ∈ theory D x ∧
        (∀ l, lt l (pw two L_k) ∈ theory D x → le (inst2 u l (var 0)) (C_low_S * succ l) ∈ theory D x) ∧
        le I J ∈ theory D x ∧
        NaturalHistogram.boundedCopies D x b J J (var 0) d_S ∧
        (∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
          admissible D x B_low_S (inst2 b i (var 0)) (inst2 g i (var 0))))
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀
      (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S))) ∈ theory D x →
      selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀
        (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S) S))
      (remaining B X Y X w) ∈ theory D x := by
  have hA₀ : le one (splitLowerConst C_low_S B_low_S d_S) ∈ theory D x := by
    ipra_derive [hC_low_S]; exact splitLowerConst_ge_one hC_low_S
  have hA₁ : le one (splitLowerConst C_low_H B_low_H d_H) ∈ theory D x := by
    ipra_derive [hC_low_H]; exact splitLowerConst_ge_one hC_low_H
  have hB₀ : le one (coefficient d_H one Z_H) ∈ theory D x := by
    ipra_derive [hd_H, hZ_H]; exact coefficient_ge_one hd_H (le_refl one) hZ_H
  have hB₁ : le one (coefficient d_S one Z_S) ∈ theory D x := by
    ipra_derive [hd_S, hZ_S]; exact coefficient_ge_one hd_S (le_refl one) hZ_S
  have hR : le two (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S)
      ∈ theory D x := by
    ipra_derive [hC_low_S, hC_low_H, hd_H, hZ_H, hd_S, hZ_S]
    exact autoTwoFieldGeomRatio_ge_two hC_low_S hC_low_H hd_H hZ_H hd_S hZ_S
  refine geomShell_uniform_mertens_le_remaining
    H Sel G B hx hE₀ hA₀ hA₁ hB₀ hB₁ hSY cover ?_ ?_ ?_ ?_ hB_pos hB_sel
  · intro k hk
    obtain ⟨h, g, W, u, b, A, F, I, J, r, E, K, X_k, a_k, table, lift, size, long, early, cut, copies, missing⟩ :=
      shell_low_H k hk
    exact geomSchedule_low_of_splitProductTable table lift size long early cut copies missing
  · intro k hk
    obtain ⟨h, g, W, u, A, F, I, J, r, K, a_k, lift, cut, table, small, fit, cap, order, bounds⟩ :=
      shell_up_H k hk
    exact geomSchedule_up_of_splitProductTable lift cut hd_H_le hd_H hE₀ hR hz_H
      table small fit cap order bounds
  · intro k hk
    obtain ⟨h, g, W, u, A, F, I, J, r, K, a_k, lift, cut, table, small, fit, cap, order, bounds⟩ :=
      shell_up_S k hk
    exact geomSchedule_up_of_splitProductTable lift cut hd_S_le hd_S hE₀ hR hz_S
      table small fit cap order bounds
  · intro k hk
    obtain ⟨h, g, W, u, b, A, F, I, J, r, E, K, X_k, a_k, table, lift, size, long, early, cut, copies, missing⟩ :=
      shell_low_S k hk
    exact geomSchedule_low_of_splitProductTable table lift size long early cut copies missing

/-- Projected prime-product version of `geomShell_twoField_splitTables_le_remaining`. -/
theorem geomShell_twoField_splitTables_le_projected_prime {D : PRAModel} {x : D.V}
    (w_prog H Sel G : PTm 2)
    {X Y E₀ S C_low_S B_low_S d_S C_low_H B_low_H d_H C_up_H Z_H C_up_S Z_S z z_w m : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hC_low_S : le one C_low_S ∈ theory D x)
    (hC_low_H : le one C_low_H ∈ theory D x)
    (hd_H : le one d_H ∈ theory D x) (hZ_H : le one Z_H ∈ theory D x)
    (hd_H_le : le d_H C_up_H ∈ theory D x) (hz_H : le (num 3 * C_up_H) Z_H ∈ theory D x)
    (hd_S : le one d_S ∈ theory D x) (hZ_S : le one Z_S ∈ theory D x)
    (hd_S_le : le d_S C_up_S ∈ theory D x) (hz_S : le (num 3 * C_up_S) Z_S ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S) S))
      (succ Y) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀
        (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀
          (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S))) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (shell_low_H : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      ∃ (h g W u b : PTm 2) (A F : PTm 3) (I J r E K X_k a_k : PTm 1),
        productTable D x g W u A F I J r E K X_k a_k ∧
        repeats D x g natEulerTable H h I N_k (var 0) z m ∧
        (∀ l, lt l E ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x) ∧
        le (pw two L_k) K ∈ theory D x ∧
        (∀ l, lt l (pw two L_k) ∈ theory D x → le (inst2 u l (var 0)) (C_low_H * succ l) ∈ theory D x) ∧
        le I J ∈ theory D x ∧
        NaturalHistogram.boundedCopies D x b J J (var 0) d_H ∧
        (∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
          admissible D x B_low_H (inst2 b i (var 0)) (inst2 g i (var 0))))
    (shell_up_H : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      let X_k := sieveCutoff one d_H L_k C_up_H Z_H
      ∃ (h g W u : PTm 2) (A F : PTm 3) (I J r K a_k : PTm 1),
        repeats D x g natEulerTable H h I N_k (var 0) z m ∧
        le I J ∈ theory D x ∧
        productTable D x g W u A F I J r (C_up_H * X_k) K X_k a_k ∧
        (∀ t, lt t I ∈ theory D x →
          (Primes.prime (succ (succ (inst2 g t (var 0)))) ⋏
            le (succ (succ (inst2 g t (var 0)))) (pw two L_k)) ∈ theory D x) ∧
        (∀ t, lt t J ∈ theory D x → le (succ (succ (inst2 g t (var 0)))) X_k ∈ theory D x) ∧
        (∀ b, lt b X_k ∈ theory D x → le (count g J (var 0) b) d_H ∈ theory D x) ∧
        sorted D x u (C_up_H * X_k) ∧
        (∀ l, lt l (C_up_H * X_k) ∈ theory D x →
          le one (inst2 u l (var 0)) ∈ theory D x ∧
            lt l (C_up_H * inst2 u l (var 0)) ∈ theory D x))
    (shell_up_S : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      let X_k := sieveCutoff one d_S L_k C_up_S Z_S
      ∃ (h g W u : PTm 2) (A F : PTm 3) (I J r K a_k : PTm 1),
        repeats D x g natEulerTable Sel h I N_k (var 0) z (two * m) ∧
        le I J ∈ theory D x ∧
        productTable D x g W u A F I J r (C_up_S * X_k) K X_k a_k ∧
        (∀ t, lt t I ∈ theory D x →
          (Primes.prime (succ (succ (inst2 g t (var 0)))) ⋏
            le (succ (succ (inst2 g t (var 0)))) (pw two L_k)) ∈ theory D x) ∧
        (∀ t, lt t J ∈ theory D x → le (succ (succ (inst2 g t (var 0)))) X_k ∈ theory D x) ∧
        (∀ b, lt b X_k ∈ theory D x → le (count g J (var 0) b) d_S ∈ theory D x) ∧
        sorted D x u (C_up_S * X_k) ∧
        (∀ l, lt l (C_up_S * X_k) ∈ theory D x →
          le one (inst2 u l (var 0)) ∈ theory D x ∧
            lt l (C_up_S * inst2 u l (var 0)) ∈ theory D x))
    (shell_low_S : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      ∃ (h g W u b : PTm 2) (A F : PTm 3) (I J r E K X_k a_k : PTm 1),
        productTable D x g W u A F I J r E K X_k a_k ∧
        repeats D x g natEulerTable Sel h I N_k (var 0) z (two * m) ∧
        (∀ l, lt l E ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x) ∧
        le (pw two L_k) K ∈ theory D x ∧
        (∀ l, lt l (pw two L_k) ∈ theory D x → le (inst2 u l (var 0)) (C_low_S * succ l) ∈ theory D x) ∧
        le I J ∈ theory D x ∧
        NaturalHistogram.boundedCopies D x b J J (var 0) d_S ∧
        (∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
          admissible D x B_low_S (inst2 b i (var 0)) (inst2 g i (var 0))))
    (h_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀
      (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S))) ∈ theory D x →
      selected D x G i z → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀
      (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S))) ∈ theory D x →
      selected D x G i z → le (two * m) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀
        (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S) S))
      (projectedProduct w_prog primeOnlyProfile X Y z_w) ∈ theory D x := by
  have hA₀ : le one (splitLowerConst C_low_S B_low_S d_S) ∈ theory D x := by
    ipra_derive [hC_low_S]; exact splitLowerConst_ge_one hC_low_S
  have hA₁ : le one (splitLowerConst C_low_H B_low_H d_H) ∈ theory D x := by
    ipra_derive [hC_low_H]; exact splitLowerConst_ge_one hC_low_H
  have hB₀ : le one (coefficient d_H one Z_H) ∈ theory D x := by
    ipra_derive [hd_H, hZ_H]; exact coefficient_ge_one hd_H (le_refl one) hZ_H
  have hB₁ : le one (coefficient d_S one Z_S) ∈ theory D x := by
    ipra_derive [hd_S, hZ_S]; exact coefficient_ge_one hd_S (le_refl one) hZ_S
  have hR : le two (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S)
      ∈ theory D x := by
    ipra_derive [hC_low_S, hC_low_H, hd_H, hZ_H, hd_S, hZ_S]
    exact autoTwoFieldGeomRatio_ge_two hC_low_S hC_low_H hd_H hZ_H hd_S hZ_S
  refine geomShell_uniform_mertens_le_projected_prime
    w_prog H Sel G hx hxy hE₀ hA₀ hA₁ hB₀ hB₁ hSY cover ?_ ?_ ?_ ?_ h_prime h_weight
  · intro k hk
    obtain ⟨h, g, W, u, b, A, F, I, J, r, E, K, X_k, a_k, table, lift, size, long, early, cut, copies, missing⟩ :=
      shell_low_H k hk
    exact geomSchedule_low_of_splitProductTable table lift size long early cut copies missing
  · intro k hk
    obtain ⟨h, g, W, u, A, F, I, J, r, K, a_k, lift, cut, table, small, fit, cap, order, bounds⟩ :=
      shell_up_H k hk
    exact geomSchedule_up_of_splitProductTable lift cut hd_H_le hd_H hE₀ hR hz_H
      table small fit cap order bounds
  · intro k hk
    obtain ⟨h, g, W, u, A, F, I, J, r, K, a_k, lift, cut, table, small, fit, cap, order, bounds⟩ :=
      shell_up_S k hk
    exact geomSchedule_up_of_splitProductTable lift cut hd_S_le hd_S hE₀ hR hz_S
      table small fit cap order bounds
  · intro k hk
    obtain ⟨h, g, W, u, b, A, F, I, J, r, E, K, X_k, a_k, table, lift, size, long, early, cut, copies, missing⟩ :=
      shell_low_S k hk
    exact geomSchedule_low_of_splitProductTable table lift size long early cut copies missing

/-- Direct derivation of `ReciprocalWindow.weightedProductBound` for arbitrary multiplicity
`m` from per-shell `SplitPrimeEstimates.productTable` lower/upper witnesses on `(H, m, d_H)`
and `(Sel, two * m, d_S)`. -/
theorem weightedProductBound_of_twoField_splitTables {D : PRAModel} {x : D.V}
    (w_prog H Sel G : PTm 2)
    {X Y E₀ S C_low_S B_low_S d_S C_low_H B_low_H d_H C_up_H Z_H C_up_S Z_S z z_w m a m_rank : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hC_low_S : le one C_low_S ∈ theory D x)
    (hC_low_H : le one C_low_H ∈ theory D x)
    (hd_H : le one d_H ∈ theory D x) (hZ_H : le one Z_H ∈ theory D x)
    (hd_H_le : le d_H C_up_H ∈ theory D x) (hz_H : le (num 3 * C_up_H) Z_H ∈ theory D x)
    (hd_S : le one d_S ∈ theory D x) (hZ_S : le one Z_S ∈ theory D x)
    (hd_S_le : le d_S C_up_S ∈ theory D x) (hz_S : le (num 3 * C_up_S) Z_S ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S) S))
      (succ Y) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀
        (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀
          (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S))) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (shell_low_H : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      ∃ (h g W u b : PTm 2) (A F : PTm 3) (I J r E K X_k a_k : PTm 1),
        productTable D x g W u A F I J r E K X_k a_k ∧
        repeats D x g natEulerTable H h I N_k (var 0) z m ∧
        (∀ l, lt l E ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x) ∧
        le (pw two L_k) K ∈ theory D x ∧
        (∀ l, lt l (pw two L_k) ∈ theory D x → le (inst2 u l (var 0)) (C_low_H * succ l) ∈ theory D x) ∧
        le I J ∈ theory D x ∧
        NaturalHistogram.boundedCopies D x b J J (var 0) d_H ∧
        (∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
          admissible D x B_low_H (inst2 b i (var 0)) (inst2 g i (var 0))))
    (shell_up_H : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      let X_k := sieveCutoff one d_H L_k C_up_H Z_H
      ∃ (h g W u : PTm 2) (A F : PTm 3) (I J r K a_k : PTm 1),
        repeats D x g natEulerTable H h I N_k (var 0) z m ∧
        le I J ∈ theory D x ∧
        productTable D x g W u A F I J r (C_up_H * X_k) K X_k a_k ∧
        (∀ t, lt t I ∈ theory D x →
          (Primes.prime (succ (succ (inst2 g t (var 0)))) ⋏
            le (succ (succ (inst2 g t (var 0)))) (pw two L_k)) ∈ theory D x) ∧
        (∀ t, lt t J ∈ theory D x → le (succ (succ (inst2 g t (var 0)))) X_k ∈ theory D x) ∧
        (∀ b, lt b X_k ∈ theory D x → le (count g J (var 0) b) d_H ∈ theory D x) ∧
        sorted D x u (C_up_H * X_k) ∧
        (∀ l, lt l (C_up_H * X_k) ∈ theory D x →
          le one (inst2 u l (var 0)) ∈ theory D x ∧
            lt l (C_up_H * inst2 u l (var 0)) ∈ theory D x))
    (shell_up_S : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      let X_k := sieveCutoff one d_S L_k C_up_S Z_S
      ∃ (h g W u : PTm 2) (A F : PTm 3) (I J r K a_k : PTm 1),
        repeats D x g natEulerTable Sel h I N_k (var 0) z (two * m) ∧
        le I J ∈ theory D x ∧
        productTable D x g W u A F I J r (C_up_S * X_k) K X_k a_k ∧
        (∀ t, lt t I ∈ theory D x →
          (Primes.prime (succ (succ (inst2 g t (var 0)))) ⋏
            le (succ (succ (inst2 g t (var 0)))) (pw two L_k)) ∈ theory D x) ∧
        (∀ t, lt t J ∈ theory D x → le (succ (succ (inst2 g t (var 0)))) X_k ∈ theory D x) ∧
        (∀ b, lt b X_k ∈ theory D x → le (count g J (var 0) b) d_S ∈ theory D x) ∧
        sorted D x u (C_up_S * X_k) ∧
        (∀ l, lt l (C_up_S * X_k) ∈ theory D x →
          le one (inst2 u l (var 0)) ∈ theory D x ∧
            lt l (C_up_S * inst2 u l (var 0)) ∈ theory D x))
    (shell_low_S : ∀ k, le k S ∈ theory D x →
      let R := autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      ∃ (h g W u b : PTm 2) (A F : PTm 3) (I J r E K X_k a_k : PTm 1),
        productTable D x g W u A F I J r E K X_k a_k ∧
        repeats D x g natEulerTable Sel h I N_k (var 0) z (two * m) ∧
        (∀ l, lt l E ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x) ∧
        le (pw two L_k) K ∈ theory D x ∧
        (∀ l, lt l (pw two L_k) ∈ theory D x → le (inst2 u l (var 0)) (C_low_S * succ l) ∈ theory D x) ∧
        le I J ∈ theory D x ∧
        NaturalHistogram.boundedCopies D x b J J (var 0) d_S ∧
        (∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
          admissible D x B_low_S (inst2 b i (var 0)) (inst2 g i (var 0))))
    (h_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀
      (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S))) ∈ theory D x →
      selected D x G i z → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀
      (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S))) ∈ theory D x →
      selected D x G i z → le (two * m) (inst2 w_prog (succ i) z_w) ∈ theory D x)
    (hcov : le (pw Y (X * Y))
      (pw X (X * Y) *
        pw two (geomShellGainSum X Y E₀
          (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S) S +
          allowance m_rank Y a)) ∈ theory D x) :
    weightedProductBound w_prog X Y z_w a m_rank ∈ theory D x := by
  have hA₀ : le one (splitLowerConst C_low_S B_low_S d_S) ∈ theory D x := by
    ipra_derive [hC_low_S]; exact splitLowerConst_ge_one hC_low_S
  have hA₁ : le one (splitLowerConst C_low_H B_low_H d_H) ∈ theory D x := by
    ipra_derive [hC_low_H]; exact splitLowerConst_ge_one hC_low_H
  have hB₀ : le one (coefficient d_H one Z_H) ∈ theory D x := by
    ipra_derive [hd_H, hZ_H]; exact coefficient_ge_one hd_H (le_refl one) hZ_H
  have hB₁ : le one (coefficient d_S one Z_S) ∈ theory D x := by
    ipra_derive [hd_S, hZ_S]; exact coefficient_ge_one hd_S (le_refl one) hZ_S
  have hR : le two (autoTwoFieldGeomRatio C_low_S B_low_S d_S C_low_H B_low_H d_H Z_H Z_S)
      ∈ theory D x := by
    ipra_derive [hC_low_S, hC_low_H, hd_H, hZ_H, hd_S, hZ_S]
    exact autoTwoFieldGeomRatio_ge_two hC_low_S hC_low_H hd_H hZ_H hd_S hZ_S
  refine weightedProductBound_of_geomShell_uniform_mertens
    w_prog H Sel G hx hxy hE₀ hA₀ hA₁ hB₀ hB₁ hSY cover ?_ ?_ ?_ ?_ h_prime h_weight hcov
  · intro k hk
    obtain ⟨h, g, W, u, b, A, F, I, J, r, E, K, X_k, a_k, table, lift, size, long, early, cut, copies, missing⟩ :=
      shell_low_H k hk
    exact geomSchedule_low_of_splitProductTable table lift size long early cut copies missing
  · intro k hk
    obtain ⟨h, g, W, u, A, F, I, J, r, K, a_k, lift, cut, table, small, fit, cap, order, bounds⟩ :=
      shell_up_H k hk
    exact geomSchedule_up_of_splitProductTable lift cut hd_H_le hd_H hE₀ hR hz_H
      table small fit cap order bounds
  · intro k hk
    obtain ⟨h, g, W, u, A, F, I, J, r, K, a_k, lift, cut, table, small, fit, cap, order, bounds⟩ :=
      shell_up_S k hk
    exact geomSchedule_up_of_splitProductTable lift cut hd_S_le hd_S hE₀ hR hz_S
      table small fit cap order bounds
  · intro k hk
    obtain ⟨h, g, W, u, b, A, F, I, J, r, E, K, X_k, a_k, table, lift, size, long, early, cut, copies, missing⟩ :=
      shell_low_S k hk
    exact geomSchedule_low_of_splitProductTable table lift size long early cut copies missing

-- ============================================================================
-- Section 2: Unit-stride `dyadicEulerSchedule` & Abel-Stirling bridge
-- ============================================================================

/-- Wrap `SplitPrimeEstimates.productTable.split_lower` at a unit-stride
dyadic-schedule node `N_k = 2^{E₀ + k} - 2`. -/
theorem dyadicSchedule_low_of_splitProductTable {D : PRAModel} {x : D.V}
    {Sel h g W u b : PTm 2} {A F : PTm 3}
    {E₀ k mult z I J r E K X a C B d : PTm 1}
    (table : productTable D x g W u A F I J r E K X a)
    (lift : repeats D x g natEulerTable Sel h I (inst2 dyadicEulerSchedule k E₀) (var 0) z mult)
    (size : ∀ l, lt l E ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x)
    (long : le (pw two (E₀ + k)) K ∈ theory D x)
    (early : ∀ l, lt l (pw two (E₀ + k)) ∈ theory D x →
      le (inst2 u l (var 0)) (C * succ l) ∈ theory D x)
    (cut : le I J ∈ theory D x)
    (copies : NaturalHistogram.boundedCopies D x b J J (var 0) d)
    (missing : ∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
      admissible D x B (inst2 b i (var 0)) (inst2 g i (var 0))) :
    le ((E₀ + k) * pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) mult)
       (splitLowerConst C B d *
          pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule k E₀) z) mult) ∈ theory D x :=
  table.split_lower lift size long early cut copies missing
    (of_derivation .nil (le_trans (le_add_left (E₀ + k) two)
      (le_congr (one_mul (two + (E₀ + k))) (.eqRefl _)
        (mul_le_mul_right _ Common.one_le_two))))

/-- Wrap `SplitPrimeEstimates.productTable.split_upper` at a unit-stride
dyadic-schedule node `N_k = 2^{E₀ + k} - 2`. -/
theorem dyadicSchedule_up_of_splitProductTable {D : PRAModel} {x : D.V}
    {Sel h g W u : PTm 2} {A F : PTm 3}
    {E₀ k mult z I J r K a d C Z : PTm 1}
    (lift : repeats D x g natEulerTable Sel h I (inst2 dyadicEulerSchedule k E₀) (var 0) z mult)
    (cut : le I J ∈ theory D x) (hd : le d C ∈ theory D x)
    (degree : le one d ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hz : le (num 3 * C) Z ∈ theory D x)
    (table : productTable D x g W u A F I J r (C * sieveCutoff one d (E₀ + k) C Z)
      K (sieveCutoff one d (E₀ + k) C Z) a)
    (small : ∀ t, lt t I ∈ theory D x →
      (Primes.prime (succ (succ (inst2 g t (var 0)))) ⋏
        le (succ (succ (inst2 g t (var 0)))) (pw two (E₀ + k))) ∈ theory D x)
    (fit : ∀ t, lt t J ∈ theory D x →
      le (succ (succ (inst2 g t (var 0)))) (sieveCutoff one d (E₀ + k) C Z) ∈ theory D x)
    (cap : ∀ b, lt b (sieveCutoff one d (E₀ + k) C Z) ∈ theory D x →
      le (count g J (var 0) b) d ∈ theory D x)
    (order : sorted D x u (C * sieveCutoff one d (E₀ + k) C Z))
    (bounds : ∀ l, lt l (C * sieveCutoff one d (E₀ + k) C Z) ∈ theory D x →
      le one (inst2 u l (var 0)) ∈ theory D x ∧
        lt l (C * inst2 u l (var 0)) ∈ theory D x) :
    le (pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule k E₀) z) mult)
       (coefficient d one Z * (E₀ + k) *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) mult) ∈ theory D x :=
  table.split_upper lift cut hd degree
    (by ipra_derive [hE₀]; exact le_trans (le_succ_self one) (le_trans hE₀ (le_add_right E₀ k)))
    hz small fit cap order bounds

private theorem abel_payment_cancel {ErrT Y Q X ST Allow : PTm n}
    (hErr : Γ ⊢[PRAAx] le one ErrT)
    (hproj : Γ ⊢[PRAAx] le (pw two ST) (ErrT * Q))
    (hcov : Γ ⊢[PRAAx] le (ErrT * Y) (X * pw two (ST + Allow))) :
    Γ ⊢[PRAAx] le Y (Q * X * pw two Allow) := by
  have h1 : Γ ⊢[PRAAx] le (ErrT * Y) (X * (pw two ST * pw two Allow)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl X) (pw_add two ST Allow)) hcov
  have h2 : Γ ⊢[PRAAx] le (X * (pw two ST * pw two Allow))
      (X * ((ErrT * Q) * pw two Allow)) :=
    mul_le_mul_left X (mul_le_mul_right (pw two Allow) hproj)
  have h3 : Γ ⊢[PRAAx] le (ErrT * Y) (ErrT * (Q * X * pw two Allow)) :=
    le_congr (.eqRefl _)
      (by ipra_ring : Γ ⊢[PRAAx] X * ((ErrT * Q) * pw two Allow) ≐
        ErrT * (Q * X * pw two Allow))
      (le_trans h1 h2)
  exact Common.mul_cancel_le hErr h3

/-- Direct derivation of `ReciprocalWindow.weightedProductBound` from
`DyadicAbelReciprocalWindowBounds.dyadic_abel_unit_mertens_le_projected_prime`
and the error-adjusted payment inequality `Err^T · Y^{XY} ≤ X^{XY} · 2^{S·T + allowance}`. -/
theorem weightedProductBound_of_dyadic_abel_unit_mertens {D : PRAModel} {x : D.V}
    (w_prog H Sel G : PTm 2) {X Y E₀ S K₀ c z z_w m T a m_rank : PTm 1}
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
      selected D x G i z → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x →
      selected D x G i z → le (two * m) (inst2 w_prog (succ i) z_w) ∈ theory D x)
    (hcov_abel : le (pw (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀) T * pw Y (X * Y))
      (pw X (X * Y) * pw two (S * T + allowance m_rank Y a)) ∈ theory D x) :
    weightedProductBound w_prog X Y z_w a m_rank ∈ theory D x := by
  have hproj := dyadic_abel_unit_mertens_le_projected_prime
    w_prog H Sel G hx hxy hE₀ hc hSY hT cover
    low_H_top up_S_top up_H_node low_S_node h_prime h_weight
  have hErr : le one (pw (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀) T) ∈ theory D x := by
    ipra_derive [hE₀]
    exact pw_one_le (Common.one_le_mul _ _
      (pw_one_le (Common.one_le_succ K₀) E₀)
      (pw_one_le (le_trans (le_succ_self one)
        (le_trans hE₀ (le_trans (le_add_right E₀ S) (le_add_right (E₀ + S) K₀)))) K₀)) T
  ipra_derive [hErr, hproj, hcov_abel]
  exact abel_payment_cancel hErr hproj hcov_abel

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
