import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalFold

/-! Moving the rational base of the original clipped entry fold preserves
its exact crossing and arithmetic coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryDistance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianFastValueCut (distance_difference_same)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (bounded_power_integer unit_disk_power_difference)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left power)
open GaussianRationalRoundedPower (distance_mul_left_one multiply_distance_bound)
open PrimeRemainderGeometricHinge (crossing)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderRationalColumnSuffix
  (columnCoefficient columnDenominatorBase columnNumeratorBase large_base_positive small_base_le)
open PrimeRemainderRationalFold (entryValue)
open PrimeRemainderRationalHinge (originalHinge)
open PrimeRemainderRationalSuffixFactors
  (gap_covers_common_mass negative_suffix_factor_bounded negative_suffix_factor_distance)
open PrimeRemainderRationalTerminal (columnEntry)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_radius (U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] le U V) :
    Γ ⊢[PRAAx] bounded (radiusPoint U V) one one :=
  bounded_radius_mono _ _ _ _ _ hV (le_refl one)
    (le_congr (Common.mul_one_right U).eqSymm (one_mul V).eqSymm huv) (radius_bounded U V hV)

private theorem column_rate (positive : Bool) (grid : Grid) (horizon U V : PTm 1)
    (data : SmoothingData) (x : PTm n) (hV : Γ ⊢[PRAAx] le one (scalarAt V (sndT x))) :
    let h := originalHinge grid horizon data
    let A := scalarAt h.largeBase x
    let B := scalarAt (if positive then h.largeBase else h.smallBase) x
    let u := scalarAt U (sndT x)
    let v := scalarAt V (sndT x)
    let W := radiusPoint (columnNumeratorBase positive grid horizon U data x)
      (columnDenominatorBase grid horizon V data x)
    Γ ⊢[PRAAx] qmul (radiusPoint B A) (radiusPoint u v) ≐ W := by
  intro h A B u v W
  exact (radius_multiply B A u v (large_base_positive grid horizon data x) hV).eqTrans
    (radius_congr (mul_comm B u) (mul_comm A v))

private theorem column_rate_compare (positive : Bool) (grid : Grid) (horizon U V W Z : PTm 1)
    (data : SmoothingData) (x E H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V (sndT x))) (hZ : Γ ⊢[PRAAx] le one (scalarAt Z (sndT x)))
    (huv : Γ ⊢[PRAAx] le (scalarAt U (sndT x)) (scalarAt V (sndT x)))
    (hwz : Γ ⊢[PRAAx] le (scalarAt W (sndT x)) (scalarAt Z (sndT x)))
    (near : Γ ⊢[PRAAx] distanceBounded (radiusPoint (scalarAt U (sndT x)) (scalarAt V (sndT x)))
      (radiusPoint (scalarAt W (sndT x)) (scalarAt Z (sndT x))) E H) :
    let p := radiusPoint (columnNumeratorBase positive grid horizon U data x)
      (columnDenominatorBase grid horizon V data x)
    let q := radiusPoint (columnNumeratorBase positive grid horizon W data x)
      (columnDenominatorBase grid horizon Z data x)
    Γ ⊢[PRAAx] bounded p one one ⋏ bounded q one one ⋏ distanceBounded p q E H := by
  intro p q
  let h := originalHinge grid horizon data
  let A := scalarAt h.largeBase x
  let B := scalarAt (if positive then h.largeBase else h.smallBase) x
  let u := radiusPoint (scalarAt U (sndT x)) (scalarAt V (sndT x))
  let v := radiusPoint (scalarAt W (sndT x)) (scalarAt Z (sndT x))
  let g := radiusPoint B A
  have cmp : Γ ⊢[PRAAx] le B A := by
    cases positive
    · exact small_base_le grid horizon data x
    · exact le_refl _
  have hg : Γ ⊢[PRAAx] bounded g one one := unit_radius B A (large_base_positive grid horizon data x) cmp
  have uRead := column_rate positive grid horizon U V data x hV
  have vRead := column_rate positive grid horizon W Z data x hZ
  have hu := bound_congr uRead (one_mul one) (.eqRefl one)
    (bounded_product_one_left (le_refl one) hg (unit_radius _ _ hV huv))
  have hv := bound_congr vRead (one_mul one) (.eqRefl one)
    (bounded_product_one_left (le_refl one) hg (unit_radius _ _ hZ hwz))
  exact .andI hu (.andI hv (distance_congr uRead vRead (.eqRefl E) (.eqRefl H)
    (multiply_distance_bound g u v E H hH hg near)))

private theorem column_entry_compare (positive : Bool) (grid : Grid) (horizon U V W Z : PTm 1)
    (data : SmoothingData) (x E H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V (sndT x))) (hZ : Γ ⊢[PRAAx] le one (scalarAt Z (sndT x)))
    (huv : Γ ⊢[PRAAx] le (scalarAt U (sndT x)) (scalarAt V (sndT x)))
    (hwz : Γ ⊢[PRAAx] le (scalarAt W (sndT x)) (scalarAt Z (sndT x)))
    (near : Γ ⊢[PRAAx] distanceBounded (radiusPoint (scalarAt U (sndT x)) (scalarAt V (sndT x)))
      (radiusPoint (scalarAt W (sndT x)) (scalarAt Z (sndT x))) E H) :
    let j := crossing (originalHinge grid horizon data) x
    let C := columnCoefficient positive grid horizon data x
    let a := columnEntry positive grid horizon U V data x
    let b := columnEntry positive grid horizon W Z data x
    Γ ⊢[PRAAx] bounded a C one ⋏ distanceBounded a b (C*(j*E)) H := by
  intro j C a b
  let p := radiusPoint (columnNumeratorBase positive grid horizon U data x)
    (columnDenominatorBase grid horizon V data x)
  let q := radiusPoint (columnNumeratorBase positive grid horizon W data x)
    (columnDenominatorBase grid horizon Z data x)
  have rates := column_rate_compare positive grid horizon U V W Z data x E H hH hV hZ huv hwz near
  have cap := radius_bounded (Γ := Γ) C one (le_refl one)
  have pow := unit_disk_power_difference p q E H j hH rates.andE₁ rates.andE₂.andE₁ rates.andE₂.andE₂
  have hp := bound_congr (.eqRefl _) (GaussianPolynomialPerturbation.one_power j) (.eqRefl one) (bounded_power_integer p one j rates.andE₁)
  exact .andI (bound_congr (.eqRefl _) (Common.mul_one_right C) (.eqRefl one)
    (bounded_product_one_left (le_refl one) cap hp)) (distance_mul_left_one hH cap pow)

/-- A perturbation of the rational base pays the two entry powers
and the variable negative factor at the same observation clock. -/
theorem original_entry_value_distance (grid : Grid) (horizon U V W Z : PTm 1) (data : SmoothingData)
    (x B D E H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V (sndT x))) (hZ : Γ ⊢[PRAAx] le one (scalarAt Z (sndT x)))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U (sndT x)) (scalarAt V (sndT x)))
    (hwz : Γ ⊢[PRAAx] lt (scalarAt W (sndT x)) (scalarAt Z (sndT x)))
    (gap : Γ ⊢[PRAAx] le (scalarAt V (sndT x)) (succ B*monus (scalarAt V (sndT x)) (scalarAt U (sndT x))))
    (gap' : Γ ⊢[PRAAx] le (scalarAt Z (sndT x)) (succ D*monus (scalarAt Z (sndT x)) (scalarAt W (sndT x))))
    (near : Γ ⊢[PRAAx] distanceBounded (radiusPoint (scalarAt U (sndT x)) (scalarAt V (sndT x)))
      (radiusPoint (scalarAt W (sndT x)) (scalarAt Z (sndT x))) E H) :
    let j := crossing (originalHinge grid horizon data) x
    let P := columnCoefficient true grid horizon data x
    let N := columnCoefficient false grid horizon data x
    let F := E*succ B+succ B*succ D*E
    Γ ⊢[PRAAx] distanceBounded (entryValue grid horizon U V data x) (entryValue grid horizon W Z data x)
      (P*(j*E)+(F*N+N*(j*E))) H := by
  intro j P N F
  let h := originalHinge grid horizon data
  let A := scalarAt h.largeBase x
  let C := scalarAt h.smallBase x
  let u := scalarAt U (sndT x)
  let v := scalarAt V (sndT x)
  let w := scalarAt W (sndT x)
  let z := scalarAt Z (sndT x)
  let f := radiusPoint (monus v u*A) (monus (v*A) (u*C))
  let f' := radiusPoint (monus z w*A) (monus (z*A) (w*C))
  have hA : Γ ⊢[PRAAx] le one A := large_base_positive grid horizon data x
  have hC : Γ ⊢[PRAAx] le C A := small_base_le grid horizon data x
  have floor (u v B : PTm n) (h : Γ ⊢[PRAAx] le u v) (d : Γ ⊢[PRAAx] le v (succ B*monus v u)) :
      Γ ⊢[PRAAx] le (v*A) (succ B*monus (v*A) (u*C)) :=
    le_trans (le_congr (.eqRefl _) (mul_assoc (succ B) (monus v u) A) (mul_le_mul_right A d))
      (mul_le_mul_left (succ B) (gap_covers_common_mass u v C A h hC))
  have factors : Γ ⊢[PRAAx] distanceBounded f f' F H :=
    negative_suffix_factor_distance u v w z C A (succ B) (succ D) E H hV hZ hA
      (Common.one_le_succ B) (Common.one_le_succ D) hH huv hwz hC
      (floor u v B (le_of_lt huv) gap) (floor w z D (le_of_lt hwz) gap') near
  have cap : Γ ⊢[PRAAx] bounded f' one one := negative_suffix_factor_bounded w z C A hA hwz hC
  have pos := column_entry_compare true grid horizon U V W Z data x E H hH hV hZ (le_of_lt huv) (le_of_lt hwz) near
  have neg := column_entry_compare false grid horizon U V W Z data x E H hH hV hZ (le_of_lt huv) (le_of_lt hwz) near
  have compare := product_distance f f' (columnEntry false grid horizon U V data x) (columnEntry false grid horizon W Z data x)
    F (N*(j*E)) H N one hH factors neg.andE₂ neg.andE₁ cap
  exact distance_congr (.eqRefl _) (.eqRefl _) (congrAdd (.eqRefl _) (congrAdd (.eqRefl _) (one_mul _))) (.eqRefl _)
    (distance_difference_same _ _ _ _ _ _ _ hH pos.andE₂ compare)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryDistance
