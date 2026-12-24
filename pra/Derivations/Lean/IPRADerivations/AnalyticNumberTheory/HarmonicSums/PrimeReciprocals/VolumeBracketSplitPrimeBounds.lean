import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.SortedThresholdRankBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.TwoFieldSplitGeomShellBounds

/-! # `SplitPrimeEstimates` and geometric-shell bounds from surface-error volume brackets

Combines `SortedThresholdRankBounds` with `SingleLabelSieve.productTable.single_bound`,
`SplitPrimeEstimates.productTable.{split_upper, split_lower}`, and
`TwoFieldSplitGeomShellBounds` so that callers supply surface-error volume brackets

```
close (E_surf · LatticeCount.surface v d_vol) (Q · N(v)) (P · v)
```

for the unweighted threshold count `N(v) = ReciprocalThreshold.count unitWeight u K (var 0) v`
instead of pointwise sorted-row-size bounds `l < C · u(l)`, `2^k ≤ K`, and `u(l) ≤ C · (l + 1)`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping
  (sorted unitWeight surfaceUpperConst surfaceLowerConst
   count_unitWeight_pos_of_unit_row count_upper_of_surface_close count_lower_of_surface_close)
open CloseExtrema (close)
open GeneratedModels (theory of_derivation)
open LatticeCount (surface)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open ReciprocalSquareProduct (admissible)
open WeightedSelection (denominator weight repeats)

/-- Every `productTable` has a unit row `k < K` with `u(k) = 1`, forcing `N(v) ≥ 1`
for every threshold `v ≥ 1`. -/
theorem productTable.count_pos_of_unit {M : PRAModel} {x : M.V}
    {g W u : PTm 2} {A F : PTm 3} {N J r E K X k v : PTm 1}
    (table : productTable M x g W u A F N J r E K X k)
    (hv : le one v ∈ theory M x) :
    le one (ReciprocalThreshold.count unitWeight u K (var 0) v) ∈ theory M x :=
  count_unitWeight_pos_of_unit_row table.unit table.size hv

/-- `SingleLabelSieve.productTable.single_bound` driven by a surface-error volume bracket
on `N(v) = ReciprocalThreshold.count unitWeight u (surfaceUpperConst P E_surf · X) (var 0) v`,
eliminating the pointwise row-size upper bound `l < C · u(l)`. -/
theorem productTable.single_bound_of_surface_close {M : PRAModel} {x : M.V}
    {g u : PTm 2} {A F : PTm 3} {N J K k d L P Q E_surf d_vol Z : PTm 1}
    (cut : le N J ∈ theory M x)
    (hd : le d (surfaceUpperConst P E_surf) ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (hQ : le one Q ∈ theory M x) (hd_vol : le one d_vol ∈ theory M x)
    (hz : le (num 3 * surfaceUpperConst P E_surf) Z ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let C := surfaceUpperConst P E_surf
    let X := sieveCutoff one d L C Z
    productTable M x g zero u A F N J one (C * X) K X k →
    (∀ t, lt t N ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g t y))) ⋏
        le (succ (succ (inst2 g t y))) (pw two L)) ∈ theory M x) →
    (∀ t, lt t J ∈ theory M x → le (succ (succ (inst2 g t y))) X ∈ theory M x) →
    (∀ b, lt b X ∈ theory M x → le (count g J y b) d ∈ theory M x) →
    sorted M x u (C * X) →
    (∀ l, lt l (C * X) ∈ theory M x → le one (inst2 u l y) ∈ theory M x) →
    (∀ v, le one v ∈ theory M x →
      close (E_surf * surface v d_vol)
        (Q * ReciprocalThreshold.count unitWeight u (C * X) y v) (P * v) ∈ theory M x) →
    le (weight g zero N y) (coefficient d one Z * L * denominator g N y) ∈ theory M x := by
  intro y C X table small fit cap order pos vol
  have upper : ∀ v, le one v ∈ theory M x →
      le (ReciprocalThreshold.count unitWeight u (C * X) y v) (C * v) ∈ theory M x := by
    intro v hv
    have hcl := vol v hv
    ipra_derive [hQ, hv, hd_vol, hcl]
    exact count_upper_of_surface_close hQ hv hd_vol hcl
  exact productTable.single_bound cut hd degree size hz table small fit cap order
    (order.lt_mul_size_of_count_upper pos upper)

/-- `SplitPrimeEstimates.productTable.split_upper` driven by a surface-error volume bracket
on `N(v)`. -/
theorem productTable.split_upper_of_surface_close {M : PRAModel} {x : M.V}
    {U S h g W u : PTm 2} {A F : PTm 3}
    {N mult y I J r K a d L P Q E_surf d_vol Z : PTm 1}
    (lift : repeats M x g U S h I N (var 0) y mult)
    (cut : le I J ∈ theory M x)
    (hd : le d (surfaceUpperConst P E_surf) ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (hQ : le one Q ∈ theory M x) (hd_vol : le one d_vol ∈ theory M x)
    (hz : le (num 3 * surfaceUpperConst P E_surf) Z ∈ theory M x) :
    let z := (var 0 : PTm 1)
    let C := surfaceUpperConst P E_surf
    let X := sieveCutoff one d L C Z
    productTable M x g W u A F I J r (C * X) K X a →
    (∀ t, lt t I ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g t z))) ⋏
        le (succ (succ (inst2 g t z))) (pw two L)) ∈ theory M x) →
    (∀ t, lt t J ∈ theory M x → le (succ (succ (inst2 g t z))) X ∈ theory M x) →
    (∀ b, lt b X ∈ theory M x → le (count g J z b) d ∈ theory M x) →
    sorted M x u (C * X) →
    (∀ l, lt l (C * X) ∈ theory M x → le one (inst2 u l z) ∈ theory M x) →
    (∀ v, le one v ∈ theory M x →
      close (E_surf * surface v d_vol)
        (Q * ReciprocalThreshold.count unitWeight u (C * X) z v) (P * v) ∈ theory M x) →
    le (pw (weight U S N y) mult) (coefficient d one Z * L * pw (denominator U N y) mult)
      ∈ theory M x := by
  intro z C X table small fit cap order pos vol
  exact lift.upper
    (productTable.single_bound_of_surface_close cut hd degree size hQ hd_vol hz
      table.single small fit cap order pos vol)

/-- `SplitPrimeEstimates.productTable.split_lower` driven by a surface-error volume bracket
on `N(v)`, eliminating both `long : 2^k ≤ K` and `early : u(l) ≤ C · (l + 1)`. -/
theorem productTable.split_lower_of_surface_close {M : PRAModel} {x : M.V}
    {U S h g W u b : PTm 2} {A F : PTm 3}
    {N mult y I J r E K X a k B d L P Q E_surf d_vol : PTm 1}
    (table : productTable M x g W u A F I J r E K X a)
    (lift : repeats M x g U S h I N (var 0) y mult)
    (order : sorted M x u K)
    (size : ∀ l, lt l E ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (hP : le one P ∈ theory M x) (hQ : le one Q ∈ theory M x) (hd_vol : le one d_vol ∈ theory M x)
    (vol : ∀ v, le one v ∈ theory M x →
      le v (surfaceLowerConst Q E_surf d_vol * pw two k) ∈ theory M x →
      close (E_surf * surface v d_vol)
        (Q * ReciprocalThreshold.count unitWeight u K (var 0) v) (P * v) ∈ theory M x)
    (cut : le I J ∈ theory M x)
    (copies : NaturalHistogram.boundedCopies M x b J J (var 0) d)
    (missing : ∀ i, lt i J ∈ theory M x → le I i ∈ theory M x →
      admissible M x B (inst2 b i (var 0)) (inst2 g i (var 0)))
    (blocks : le L (two * (two + k)) ∈ theory M x) :
    le (L * pw (denominator U N y) mult)
       (splitLowerConst (surfaceLowerConst Q E_surf d_vol) B d * pw (weight U S N y) mult)
      ∈ theory M x := by
  have hC : le one (surfaceLowerConst Q E_surf d_vol) ∈ theory M x := by
    ipra_derive [hQ]; exact BinaryDamping.surfaceLowerConst_ge_one hQ
  have lower : ∀ v, le one v ∈ theory M x →
      le v (surfaceLowerConst Q E_surf d_vol * pw two k) ∈ theory M x →
      le v (surfaceLowerConst Q E_surf d_vol *
        ReciprocalThreshold.count unitWeight u K (var 0) v) ∈ theory M x := by
    intro v hv hle
    have hpos := table.count_pos_of_unit hv
    have hcl := vol v hv hle
    ipra_derive [hP, hv, hd_vol, hpos, hcl]
    exact count_lower_of_surface_close hP hv hd_vol hpos hcl
  exact table.split_lower lift size
    (BinaryDamping.sorted.dyadic_length_of_count_lower hC lower)
    (order.early_size_of_count_lower hC lower)
    cut copies missing blocks

/-- Geometric-schedule `low_S`/`low_H` wrapper driven by a surface-error volume bracket
on `N(v)`. -/
theorem geomSchedule_low_of_surface_close {D : PRAModel} {x : D.V}
    {Sel h g W u b : PTm 2} {A F : PTm 3}
    {E₀ R k mult z I J r E K X a B d P Q E_surf d_vol : PTm 1}
    (table : productTable D x g W u A F I J r E K X a)
    (lift : repeats D x g natEulerTable Sel h I
      (inst2 geomEulerSchedule k (pairT E₀ R)) (var 0) z mult)
    (order : sorted D x u K)
    (size : ∀ l, lt l E ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x)
    (hP : le one P ∈ theory D x) (hQ : le one Q ∈ theory D x) (hd_vol : le one d_vol ∈ theory D x)
    (vol : ∀ v, le one v ∈ theory D x →
      le v (surfaceLowerConst Q E_surf d_vol * pw two (E₀ * pw R k)) ∈ theory D x →
      close (E_surf * surface v d_vol)
        (Q * ReciprocalThreshold.count unitWeight u K (var 0) v) (P * v) ∈ theory D x)
    (cut : le I J ∈ theory D x)
    (copies : NaturalHistogram.boundedCopies D x b J J (var 0) d)
    (missing : ∀ i, lt i J ∈ theory D x → le I i ∈ theory D x →
      admissible D x B (inst2 b i (var 0)) (inst2 g i (var 0))) :
    le ((E₀ * pw R k) *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z) mult)
       (splitLowerConst (surfaceLowerConst Q E_surf d_vol) B d *
          pw (weight natEulerTable Sel (inst2 geomEulerSchedule k (pairT E₀ R)) z) mult)
      ∈ theory D x :=
  table.split_lower_of_surface_close lift order size hP hQ hd_vol vol cut copies missing
    (of_derivation .nil (le_trans (le_add_left (E₀ * pw R k) two)
      (le_congr (one_mul (two + E₀ * pw R k)) (.eqRefl _)
        (mul_le_mul_right _ Common.one_le_two))))

/-- Geometric-schedule `up_S`/`up_H` wrapper driven by a surface-error volume bracket
on `N(v)`. -/
theorem geomSchedule_up_of_surface_close {D : PRAModel} {x : D.V}
    {Sel h g W u : PTm 2} {A F : PTm 3}
    {E₀ R k mult z I J r K a d P Q E_surf d_vol Z : PTm 1}
    (lift : repeats D x g natEulerTable Sel h I
      (inst2 geomEulerSchedule k (pairT E₀ R)) (var 0) z mult)
    (cut : le I J ∈ theory D x)
    (hd : le d (surfaceUpperConst P E_surf) ∈ theory D x)
    (degree : le one d ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hR : le two R ∈ theory D x)
    (hQ : le one Q ∈ theory D x) (hd_vol : le one d_vol ∈ theory D x)
    (hz : le (num 3 * surfaceUpperConst P E_surf) Z ∈ theory D x)
    (table : productTable D x g W u A F I J r
      (surfaceUpperConst P E_surf * sieveCutoff one d (E₀ * pw R k) (surfaceUpperConst P E_surf) Z)
      K (sieveCutoff one d (E₀ * pw R k) (surfaceUpperConst P E_surf) Z) a)
    (small : ∀ t, lt t I ∈ theory D x →
      (Primes.prime (succ (succ (inst2 g t (var 0)))) ⋏
        le (succ (succ (inst2 g t (var 0)))) (pw two (E₀ * pw R k))) ∈ theory D x)
    (fit : ∀ t, lt t J ∈ theory D x →
      le (succ (succ (inst2 g t (var 0))))
        (sieveCutoff one d (E₀ * pw R k) (surfaceUpperConst P E_surf) Z) ∈ theory D x)
    (cap : ∀ b, lt b (sieveCutoff one d (E₀ * pw R k) (surfaceUpperConst P E_surf) Z) ∈ theory D x →
      le (count g J (var 0) b) d ∈ theory D x)
    (order : sorted D x u
      (surfaceUpperConst P E_surf * sieveCutoff one d (E₀ * pw R k) (surfaceUpperConst P E_surf) Z))
    (pos : ∀ l, lt l
      (surfaceUpperConst P E_surf * sieveCutoff one d (E₀ * pw R k) (surfaceUpperConst P E_surf) Z)
      ∈ theory D x → le one (inst2 u l (var 0)) ∈ theory D x)
    (vol : ∀ v, le one v ∈ theory D x →
      close (E_surf * surface v d_vol)
        (Q * ReciprocalThreshold.count unitWeight u
          (surfaceUpperConst P E_surf * sieveCutoff one d (E₀ * pw R k) (surfaceUpperConst P E_surf) Z)
          (var 0) v) (P * v) ∈ theory D x) :
    le (pw (weight natEulerTable Sel (inst2 geomEulerSchedule k (pairT E₀ R)) z) mult)
       (coefficient d one Z * (E₀ * pw R k) *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) z) mult)
      ∈ theory D x :=
  productTable.split_upper_of_surface_close lift cut hd degree
    (by
      ipra_derive [hE₀, hR]
      exact Common.one_le_mul _ _ (le_trans (le_succ_self one) hE₀)
        (pw_one_le (le_trans (le_succ_self one) hR) k))
    hQ hd_vol hz table small fit cap order pos vol

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
