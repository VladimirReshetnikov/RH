import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.NatPrimeMertensUpperBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SplitPrimeEstimates

/-! # Unconditional `m = 1` geometric-shell bounds and `SplitPrimeEstimates` bridge

Combines:
* Wave 57 (`UniformConstantGeomShellBounds`): eliminates `hdoub` identically via `autoGeomRatio`.
* Wave 58 (`NatPrimeEulerDominationBounds`): eliminates `low_H`, `hA₁`, and `h_prime` via `EulerDomination`.
* Wave 59 (`NatPrimeMertensUpperBounds`): eliminates `up_H` and `hB₀` at `m = one` via `natMertensUpperConst`.

And bridges `SplitPrimeEstimates.productTable.{split_lower, split_upper}` directly
into the geometric-shell `low_S` / `up_S` hypotheses at `mult = two * one`, producing
`ReciprocalWindow.weightedProductBound` directly from per-shell `productTable` +
`repeats` witnesses for the complementary selector `Sel`.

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
open ReciprocalWindow (remaining projectedProduct primeOnlyProfile allowance weightedProductBound)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)
open WeightedSelection (denominator weight selected repeats)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Zero-`hdoub`, zero-`low_H`, zero-`up_H` bounds at `m = 1`
-- ============================================================================

/-- Canonical geometric ratio for `m = one` with `A₁ = pw two one` and
`B₀ = natMertensUpperConst`. -/
def autoQuadraticGeomRatio {n : ℕ} (A₀ B₁ : PTm n) : PTm n :=
  autoGeomRatio A₀ (pw two one) natMertensUpperConst B₁

theorem autoQuadraticGeomRatio_ge_two {A₀ B₁ : PTm n}
    (hA₀ : Γ ⊢[PRAAx] le one A₀) (hB₁ : Γ ⊢[PRAAx] le one B₁) :
    Γ ⊢[PRAAx] le two (autoQuadraticGeomRatio A₀ B₁) :=
  autoGeomRatio_ge_two hA₀ (pw_one_le Common.one_le_two one) natMertensUpperConst_ge_one hB₁

/-- **Zero-`hdoub`, zero-`low_H`, zero-`up_H` geometric-shell bound into `remaining`**
at `m = one`, discharging `low_H`, `up_H`, `hA₁`, `hB₀` unconditionally on `natEulerTable`. -/
theorem geomShell_natPrime_m1_le_remaining {D : PRAModel} {x : D.V}
    (Sel G B : PTm 2) {X Y E₀ S A₀ B₁ z w : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x)
    (hB₁ : le one B₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoQuadraticGeomRatio A₀ B₁) S)) (succ Y) ∈ theory D x)
    (cover_prime : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) i ∈ theory D x →
        (isP (succ (succ i)) ≐ one) ∈ theory D x →
        selected D x Sel i z ∨ selected D x G i z)
    (up_S : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one))
         (B₁ * (E₀ * pw (autoQuadraticGeomRatio A₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoQuadraticGeomRatio A₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one))
         (A₀ * pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) ∈ theory D x →
      selected D x G i z →
      le (pw (succ (succ i)) (two * one)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ (autoQuadraticGeomRatio A₀ B₁) S))
      (remaining B X Y X w) ∈ theory D x := by
  have hB₀ : le one (natMertensUpperConst : PTm 1) ∈ theory D x :=
    of_derivation .nil natMertensUpperConst_ge_one
  have hR : le two (autoQuadraticGeomRatio A₀ B₁) ∈ theory D x := by
    ipra_derive [hA₀, hB₁]
    exact autoQuadraticGeomRatio_ge_two hA₀ hB₁
  exact geomShell_natPrime_uniform_le_remaining
    Sel G B hx hE₀ (of_derivation .nil (le_refl one)) hA₀ hB₀ hB₁ hSY
    cover_prime
    (fun k _ => natPrime_geomSchedule_up_H_m1 z hE₀ hR)
    up_S low_S hB_pos hB_sel

/-- Projection of `geomShell_natPrime_m1_le_remaining` into
`projectedProduct w_prog primeOnlyProfile X Y z_w`. -/
theorem geomShell_natPrime_m1_le_projected_prime {D : PRAModel} {x : D.V}
    (w_prog Sel G : PTm 2) {X Y E₀ S A₀ B₁ z z_w : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x)
    (hB₁ : le one B₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoQuadraticGeomRatio A₀ B₁) S)) (succ Y) ∈ theory D x)
    (cover_prime : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) i ∈ theory D x →
        (isP (succ (succ i)) ≐ one) ∈ theory D x →
        selected D x Sel i z ∨ selected D x G i z)
    (up_S : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one))
         (B₁ * (E₀ * pw (autoQuadraticGeomRatio A₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoQuadraticGeomRatio A₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one))
         (A₀ * pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one)) ∈ theory D x)
    (h_G_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) ∈ theory D x →
      selected D x G i z → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) ∈ theory D x →
      selected D x G i z → le (two * one) (inst2 w_prog (succ i) z_w) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀ (autoQuadraticGeomRatio A₀ B₁) S))
      (projectedProduct w_prog primeOnlyProfile X Y z_w) ∈ theory D x := by
  have hB₀ : le one (natMertensUpperConst : PTm 1) ∈ theory D x :=
    of_derivation .nil natMertensUpperConst_ge_one
  have hR : le two (autoQuadraticGeomRatio A₀ B₁) ∈ theory D x := by
    ipra_derive [hA₀, hB₁]
    exact autoQuadraticGeomRatio_ge_two hA₀ hB₁
  exact geomShell_natPrime_uniform_le_projected_prime
    w_prog Sel G hx hxy hE₀ (of_derivation .nil (le_refl one)) hA₀ hB₀ hB₁ hSY
    cover_prime
    (fun k _ => natPrime_geomSchedule_up_H_m1 z hE₀ hR)
    up_S low_S h_G_prime h_weight

/-- Direct derivation of `ReciprocalWindow.weightedProductBound` with `m = one`
(`hdoub`, `low_H`, `up_H`, `hA₁`, `hB₀`, `h_prime` all eliminated unconditionally). -/
theorem weightedProductBound_of_geomShell_natPrime_m1 {D : PRAModel} {x : D.V}
    (w_prog Sel G : PTm 2) {X Y E₀ S A₀ B₁ z z_w a m_rank : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x)
    (hB₁ : le one B₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoQuadraticGeomRatio A₀ B₁) S)) (succ Y) ∈ theory D x)
    (cover_prime : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) i ∈ theory D x →
        (isP (succ (succ i)) ≐ one) ∈ theory D x →
        selected D x Sel i z ∨ selected D x G i z)
    (up_S : ∀ k, le k S ∈ theory D x →
      le (pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one))
         (B₁ * (E₀ * pw (autoQuadraticGeomRatio A₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoQuadraticGeomRatio A₀ B₁) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one))
         (A₀ * pw (weight natEulerTable Sel
              (inst2 geomEulerSchedule k (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) z) (two * one)) ∈ theory D x)
    (h_G_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) ∈ theory D x →
      selected D x G i z → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀ (autoQuadraticGeomRatio A₀ B₁))) ∈ theory D x →
      selected D x G i z → le (two * one) (inst2 w_prog (succ i) z_w) ∈ theory D x)
    (hcov : le (pw Y (X * Y))
      (pw X (X * Y) *
        pw two (geomShellGainSum X Y E₀ (autoQuadraticGeomRatio A₀ B₁) S +
          allowance m_rank Y a)) ∈ theory D x) :
    weightedProductBound w_prog X Y z_w a m_rank ∈ theory D x := by
  have hB₀ : le one (natMertensUpperConst : PTm 1) ∈ theory D x :=
    of_derivation .nil natMertensUpperConst_ge_one
  have hR : le two (autoQuadraticGeomRatio A₀ B₁) ∈ theory D x := by
    ipra_derive [hA₀, hB₁]
    exact autoQuadraticGeomRatio_ge_two hA₀ hB₁
  exact weightedProductBound_of_geomShell_natPrime
    w_prog Sel G hx hxy hE₀ (of_derivation .nil (le_refl one)) hA₀ hB₀ hB₁ hSY
    cover_prime
    (fun k _ => natPrime_geomSchedule_up_H_m1 z hE₀ hR)
    up_S low_S h_G_prime h_weight hcov

-- ============================================================================
-- Section 2: Direct bridge from `SplitPrimeEstimates.productTable`
-- ============================================================================

/-- Canonical lower-bound error constant from `SplitPrimeEstimates.productTable.split_lower`. -/
def splitLowerConst {n : ℕ} (C B d : PTm n) : PTm n :=
  two * (two * C * pw (succ (succ B)) d)

theorem splitLowerConst_ge_one {C B d : PTm n} (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le one (splitLowerConst C B d) := by
  unfold splitLowerConst
  exact Common.one_le_mul _ _ Common.one_le_two
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two hC)
      (pw_one_le (Common.one_le_succ _) d))

theorem coefficient_ge_one {d r Z : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r) (hZ : Γ ⊢[PRAAx] le one Z) :
    Γ ⊢[PRAAx] le one (coefficient d r Z) := by
  unfold coefficient
  have h1 : Γ ⊢[PRAAx] le one (pw two (d * r)) := pw_one_le Common.one_le_two _
  have h2 : Γ ⊢[PRAAx] le one (pw two r) := pw_one_le Common.one_le_two _
  have h3 : Γ ⊢[PRAAx] le one (pw (r * Z) r) :=
    pw_one_le (Common.one_le_mul _ _ hr hZ) r
  exact Common.one_le_mul _ _
    (Common.one_le_mul _ _
      (Common.one_le_mul _ _
        (Common.one_le_mul _ _ Common.one_le_two h1) h2)
      (Common.one_le_mul _ _ (by ipra_le!) hd))
    h3

/-- Wrap `SplitPrimeEstimates.productTable.split_lower` at a geometric-schedule node
`N_k = 2^{E₀ · R^k} - 2` into the exact `low_S` hypothesis shape. -/
theorem geomSchedule_low_of_splitProductTable {D : PRAModel} {x : D.V}
    {Sel h g W u b : PTm 2} {A F : PTm 3}
    {E₀ R k mult z I J r E K X a C B d : PTm 1}
    (table : productTable D x g W u A F I J r E K X a)
    (lift : repeats D x g natEulerTable Sel h I
      (inst2 geomEulerSchedule k (pairT E₀ R)) (var 0) z mult)
    (size : ∀ l, lt l E ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x)
    (long : le (pw two (E₀ * pw R k)) K ∈ theory D x)
    (early : ∀ l, lt l (pw two (E₀ * pw R k)) ∈ theory D x →
      le (inst2 u l (var 0)) (C * succ l) ∈ theory D x)
    (cut : le I J ∈ theory D x)
    (copies : NaturalHistogram.boundedCopies D x b J J (var 0) d)
    (missing : ∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
      admissible D x B (inst2 b i (var 0)) (inst2 g i (var 0))) :
    le ((E₀ * pw R k) *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z) mult)
       (splitLowerConst C B d *
          pw (weight natEulerTable Sel (inst2 geomEulerSchedule k (pairT E₀ R)) z) mult) ∈ theory D x :=
  table.split_lower lift size long early cut copies missing
    (of_derivation .nil (le_trans (le_add_left (E₀ * pw R k) two)
      (le_congr (one_mul (two + E₀ * pw R k)) (.eqRefl _)
        (mul_le_mul_right _ Common.one_le_two))))

/-- Wrap `SplitPrimeEstimates.productTable.split_upper` at a geometric-schedule node
`N_k = 2^{E₀ · R^k} - 2` into the exact `up_S` hypothesis shape. -/
theorem geomSchedule_up_of_splitProductTable {D : PRAModel} {x : D.V}
    {Sel h g W u : PTm 2} {A F : PTm 3}
    {E₀ R k mult z I J r K a d C Z : PTm 1}
    (lift : repeats D x g natEulerTable Sel h I
      (inst2 geomEulerSchedule k (pairT E₀ R)) (var 0) z mult)
    (cut : le I J ∈ theory D x) (hd : le d C ∈ theory D x)
    (degree : le one d ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hR : le two R ∈ theory D x)
    (hz : le (num 3 * C) Z ∈ theory D x)
    (table : productTable D x g W u A F I J r (C * sieveCutoff one d (E₀ * pw R k) C Z)
      K (sieveCutoff one d (E₀ * pw R k) C Z) a)
    (small : ∀ t, lt t I ∈ theory D x →
      (Primes.prime (succ (succ (inst2 g t (var 0)))) ⋏
        le (succ (succ (inst2 g t (var 0)))) (pw two (E₀ * pw R k))) ∈ theory D x)
    (fit : ∀ t, lt t J ∈ theory D x →
      le (succ (succ (inst2 g t (var 0)))) (sieveCutoff one d (E₀ * pw R k) C Z) ∈ theory D x)
    (cap : ∀ b, lt b (sieveCutoff one d (E₀ * pw R k) C Z) ∈ theory D x →
      le (count g J (var 0) b) d ∈ theory D x)
    (order : sorted D x u (C * sieveCutoff one d (E₀ * pw R k) C Z))
    (bounds : ∀ l, lt l (C * sieveCutoff one d (E₀ * pw R k) C Z) ∈ theory D x →
      le one (inst2 u l (var 0)) ∈ theory D x ∧
        lt l (C * inst2 u l (var 0)) ∈ theory D x) :
    le (pw (weight natEulerTable Sel (inst2 geomEulerSchedule k (pairT E₀ R)) z) mult)
       (coefficient d one Z * (E₀ * pw R k) *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z) mult) ∈ theory D x :=
  table.split_upper lift cut hd degree
    (by
      ipra_derive [hE₀, hR]
      exact Common.one_le_mul _ _ (le_trans (le_succ_self one) hE₀)
        (pw_one_le (le_trans (le_succ_self one) hR) k))
    hz small fit cap order bounds

/-- End-to-end derivation of `ReciprocalWindow.weightedProductBound` directly from
per-shell `SplitPrimeEstimates.productTable` lower/upper witnesses for `Sel` at `m = one`
(`hdoub`, `low_H`, `up_H`, `hA₁`, `hB₀`, `h_prime` all eliminated unconditionally). -/
theorem weightedProductBound_of_quadratic_splitTables {D : PRAModel} {x : D.V}
    (w_prog Sel G : PTm 2) {X Y E₀ S C_low B_low d_S C_up Z_S z z_w a m_rank : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hC_low : le one C_low ∈ theory D x)
    (hd_S : le one d_S ∈ theory D x) (hZ_S : le one Z_S ∈ theory D x)
    (hd_le : le d_S C_up ∈ theory D x) (hz_S : le (num 3 * C_up) Z_S ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoQuadraticGeomRatio
      (splitLowerConst C_low B_low d_S) (coefficient d_S one Z_S)) S)) (succ Y) ∈ theory D x)
    (cover_prime : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 geomEulerSchedule (succ k) (pairT E₀
        (autoQuadraticGeomRatio (splitLowerConst C_low B_low d_S) (coefficient d_S one Z_S)))) ∈ theory D x →
        le (inst2 geomEulerSchedule k (pairT E₀
          (autoQuadraticGeomRatio (splitLowerConst C_low B_low d_S) (coefficient d_S one Z_S)))) i ∈ theory D x →
        (isP (succ (succ i)) ≐ one) ∈ theory D x →
        selected D x Sel i z ∨ selected D x G i z)
    (shell_low : ∀ k, le k S ∈ theory D x →
      let R := autoQuadraticGeomRatio (splitLowerConst C_low B_low d_S) (coefficient d_S one Z_S)
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      ∃ (h g W u b : PTm 2) (A F : PTm 3) (I J r E K X_k a_k : PTm 1),
        productTable D x g W u A F I J r E K X_k a_k ∧
        repeats D x g natEulerTable Sel h I N_k (var 0) z (two * one) ∧
        (∀ l, lt l E ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x) ∧
        le (pw two L_k) K ∈ theory D x ∧
        (∀ l, lt l (pw two L_k) ∈ theory D x → le (inst2 u l (var 0)) (C_low * succ l) ∈ theory D x) ∧
        le I J ∈ theory D x ∧
        NaturalHistogram.boundedCopies D x b J J (var 0) d_S ∧
        (∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
          admissible D x B_low (inst2 b i (var 0)) (inst2 g i (var 0))))
    (shell_up : ∀ k, le k S ∈ theory D x →
      let R := autoQuadraticGeomRatio (splitLowerConst C_low B_low d_S) (coefficient d_S one Z_S)
      let N_k := inst2 geomEulerSchedule k (pairT E₀ R)
      let L_k := E₀ * pw R k
      let X_k := sieveCutoff one d_S L_k C_up Z_S
      ∃ (h g W u : PTm 2) (A F : PTm 3) (I J r K a_k : PTm 1),
        repeats D x g natEulerTable Sel h I N_k (var 0) z (two * one) ∧
        le I J ∈ theory D x ∧
        productTable D x g W u A F I J r (C_up * X_k) K X_k a_k ∧
        (∀ t, lt t I ∈ theory D x →
          (Primes.prime (succ (succ (inst2 g t (var 0)))) ⋏
            le (succ (succ (inst2 g t (var 0)))) (pw two L_k)) ∈ theory D x) ∧
        (∀ t, lt t J ∈ theory D x → le (succ (succ (inst2 g t (var 0)))) X_k ∈ theory D x) ∧
        (∀ b, lt b X_k ∈ theory D x → le (count g J (var 0) b) d_S ∈ theory D x) ∧
        sorted D x u (C_up * X_k) ∧
        (∀ l, lt l (C_up * X_k) ∈ theory D x →
          le one (inst2 u l (var 0)) ∈ theory D x ∧
            lt l (C_up * inst2 u l (var 0)) ∈ theory D x))
    (h_G_prime : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀
      (autoQuadraticGeomRatio (splitLowerConst C_low B_low d_S) (coefficient d_S one Z_S)))) ∈ theory D x →
      selected D x G i z → (isP (succ (succ i)) ≐ one) ∈ theory D x)
    (h_weight : ∀ i, lt i (inst2 geomEulerSchedule S (pairT E₀
      (autoQuadraticGeomRatio (splitLowerConst C_low B_low d_S) (coefficient d_S one Z_S)))) ∈ theory D x →
      selected D x G i z → le (two * one) (inst2 w_prog (succ i) z_w) ∈ theory D x)
    (hcov : le (pw Y (X * Y))
      (pw X (X * Y) *
        pw two (geomShellGainSum X Y E₀
          (autoQuadraticGeomRatio (splitLowerConst C_low B_low d_S) (coefficient d_S one Z_S)) S +
          allowance m_rank Y a)) ∈ theory D x) :
    weightedProductBound w_prog X Y z_w a m_rank ∈ theory D x := by
  have hA₀ : le one (splitLowerConst C_low B_low d_S) ∈ theory D x := by
    ipra_derive [hC_low]; exact splitLowerConst_ge_one hC_low
  have hB₁ : le one (coefficient d_S one Z_S) ∈ theory D x := by
    ipra_derive [hd_S, hZ_S]; exact coefficient_ge_one hd_S (le_refl one) hZ_S
  have hR : le two (autoQuadraticGeomRatio (splitLowerConst C_low B_low d_S) (coefficient d_S one Z_S))
      ∈ theory D x := by
    ipra_derive [hA₀, hB₁]; exact autoQuadraticGeomRatio_ge_two hA₀ hB₁
  refine weightedProductBound_of_geomShell_natPrime_m1
    w_prog Sel G hx hxy hE₀ hA₀ hB₁ hSY cover_prime ?_ ?_ h_G_prime h_weight hcov
  · intro k hk
    obtain ⟨h, g, W, u, A, F, I, J, r, K, a_k, lift, cut, table, small, fit, cap, order, bounds⟩ :=
      shell_up k hk
    exact geomSchedule_up_of_splitProductTable lift cut hd_le hd_S hE₀ hR hz_S
      table small fit cap order bounds
  · intro k hk
    obtain ⟨h, g, W, u, b, A, F, I, J, r, E, K, X_k, a_k, table, lift, size, long, early, cut, copies, missing⟩ :=
      shell_low k hk
    exact geomSchedule_low_of_splitProductTable table lift size long early cut copies missing

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
