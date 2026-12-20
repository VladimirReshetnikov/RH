import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicEntryReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowRowCutoff
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicIntervalVariation
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay

/-! Compare the stored linear harmonic charge at a geometric row
with the ordinary finite harmonic logarithm at its integer cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowFloorLog

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GammaEulerMesh (factorial_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianNaturalFraction (scaled_radius)
open GaussianEulerWeightedHalfDecay (radius_embedding)
open GaussianHarmonicIntervalPower (finite_power interval_self_zero interval_index_congr)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product qadd qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (natScale natScale_congr)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianReciprocalHorner (qadd_zero_right)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderHarmonicEntryReadback (nonnegative_interval_fraction)
open PrimeRemainderWindowRowCutoff (large rowCutoff row_cutoff_bounds small)
open RationalGaussianEmbedding (embed embed_canonical embed_congr)
open RationalGaussianNameEmbedding (distance_from_radius)
open RationalHarmonicInterval (equal_ratio_finite horizon interval)
open RationalHarmonicIntervalProduct (finite_product_error)
open RationalHarmonicIntervalVariation (finite_variation gap)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal rational cutoff and its positive integer floor have
finite harmonic logarithms within 1/n+6/M on mesh M. -/
theorem harmonic_log_floor_distance (B H M : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hM : Γ ⊢[PRAAx] le one M)
    (hn : Γ ⊢[PRAAx] le one (quo B H)) :
    let n := quo B H
    Γ ⊢[PRAAx] distanceBounded (embed (interval B H M)) (embed (interval n one M))
      (M+num 6*n) (n*M) := by
  intro n
  let D := H*n
  let t := rem B H
  let lhs := embed (interval B H M)
  let rhs := embed (interval n one M)
  let tail := embed (interval B D M)
  let product := embed (interval (n*B) (one*D) M)
  let J := n*M
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hH hn
  have hJ : Γ ⊢[PRAAx] le one J := positive_product _ _ hn hM
  have div := div_mod_at (x := B) (Common.pos_of_one_le hH)
  have dn : Γ ⊢[PRAAx] le D B := Division.mul_quo_le (Common.pos_of_one_le hH)
  have hB : Γ ⊢[PRAAx] le one B := le_trans hD dn
  have aligned : Γ ⊢[PRAAx] distanceBounded lhs product two M :=
    distance_from_radius _ _ two M hM
      (equal_ratio_finite B H (n*B) (one*D) M hB hH (positive_product _ _ hn hB)
        (positive_product _ _ (le_refl one) hD) hM (by unfold D; ipra_ring))
  have prod : Γ ⊢[PRAAx] distanceBounded product (qadd rhs tail) two M :=
    finite_product_error n one B D M hn (le_refl one) hB hD hM
  have first : Γ ⊢[PRAAx] distanceBounded lhs (qadd rhs tail) (num 4*n) J :=
    distance_radius_mono _ _ _ _ _ _ hM hJ (by
      unfold J
      exact le_congr (by ipra_ring) (.eqRefl _) (le_refl _))
      (distance_triangle_same _ _ _ two two M hM aligned prod)
  have remainder : Γ ⊢[PRAAx] gap B D one one ≐ t := by
    have p : Γ ⊢[PRAAx] monus B D ≐ t := Common.monus_of_eq div.andE₁
    have z : Γ ⊢[PRAAx] monus D B ≐ zero := dn
    exact (congrAdd
      ((congrMonus (Common.mul_one_right B) (Common.mul_one_right D)).eqTrans p)
      ((congrMonus (Common.mul_one_right D) (Common.mul_one_right B)).eqTrans z)).eqTrans (add_zero _)
  have close : Γ ⊢[PRAAx] le (n*gap B D one one) (one*D*one) :=
    le_congr (congrMul (.eqRefl n) remainder).eqSymm (by unfold D; ipra_ring)
      (mul_le_mul_left n (le_of_lt div.andE₂))
  have variation := finite_variation B D one one M one one n hB hD (le_refl one) (le_refl one) hM hn
    (le_congr (.eqRefl _) (one_mul B).eqSymm dn) (le_congr (.eqRefl _) (one_mul one).eqSymm (le_refl one)) close
  have near : Γ ⊢[PRAAx] distanceBounded tail qzero (M+two*n) J :=
    distance_congr (.eqRefl _) (interval_self_zero one M) (by ipra_ring) (.eqRefl _)
      (distance_from_radius _ _ _ _ hJ variation)
  have second : Γ ⊢[PRAAx] distanceBounded (qadd rhs tail) rhs (M+two*n) J :=
    distance_congr (.eqRefl _) (qadd_zero_right rhs (embed_canonical _)) (zero_add _) (.eqRefl J)
      (sum_distance rhs rhs tail qzero zero (M+two*n) J hJ (distance_refl_zero rhs J hJ) near)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hJ first second)

private theorem interval_radius (a b M L : PTm n)
    (hab : Γ ⊢[PRAAx] le b a) (hL : Γ ⊢[PRAAx] le (horizon a b M) L) :
    let F := fact L
    Γ ⊢[PRAAx] embed (interval a b M) ≐ radiusPoint (monus (S (M*a) F) (S (M*b) F)) F := by
  intro F
  exact (embed_congr (nonnegative_interval_fraction a b M L hab hL)).eqTrans
    (radius_embedding _ _ (factorial_positive L))

/-- At the actual selected cutoff, the original linear harmonic slope
agrees with the usual finite harmonic logarithm with the floor and
finite mesh errors kept explicit. -/
theorem original_slope_against_integer_cutoff (grid : Grid) (horizonTerm : PTm 1) (i x M L : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hi : Γ ⊢[PRAAx] le i (scalarAt horizonTerm x))
    (hM : Γ ⊢[PRAAx] le one M)
    (hSlope : Γ ⊢[PRAAx] le (horizon (succ (scalarAt grid.denominator x)) (scalarAt grid.denominator x) M) L)
    (hLog : Γ ⊢[PRAAx] le (horizon (rowCutoff grid i x) one M) L) :
    let s := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let A := pw a (num 3)
    let F := fact L
    let n := rowCutoff grid i x
    Γ ⊢[PRAAx] distanceBounded
      (radiusPoint (i*harmonicSlope a s M L) F) (radiusPoint (logNum M F n) F)
      (M+(num 6+two*(A*i))*n) (n*M) := by
  intro s a A F n
  let e := A*i
  let B := pw (large grid x) i
  let H := pw (small grid x) i
  let J := n*M
  let raw := embed (interval B H M)
  let floorLog := embed (interval n one M)
  let point := embed (interval (succ s) s M)
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive L
  have hH : Γ ⊢[PRAAx] le one H := pw_one_le (pw_one_le hS A) i
  have hn : Γ ⊢[PRAAx] le one n := (row_cutoff_bounds grid horizonTerm i x hS hi).andE₁
  have hJ : Γ ⊢[PRAAx] le one J := positive_product _ _ hn hM
  have loc := harmonic_log_floor_distance B H M hH hM hn
  have pow : Γ ⊢[PRAAx] distanceBounded raw (natScale e point) (two*e) M :=
    distance_congr (interval_index_congr (pw_pow (succ s) A i).eqSymm (pw_pow s A i).eqSymm)
      (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (finite_power (succ s) s M e (Common.one_le_succ s) hS hM)
  have powAt : Γ ⊢[PRAAx] distanceBounded (natScale e point) raw ((two*e)*n) J :=
    distance_radius_mono _ _ _ _ _ _ hM hJ
      (by unfold J; exact le_congr (by ipra_ring) (.eqRefl _) (le_refl _))
      (distance_symmetric _ _ _ _ hM pow)
  have paid := distance_triangle_same _ _ _ ((two*e)*n) (M+num 6*n) J hJ powAt loc
  let d := monus (S (M*succ s) F) (S (M*s) F)
  have slope : Γ ⊢[PRAAx] natScale e point ≐ radiusPoint (i*harmonicSlope a s M L) F :=
    (natScale_congr (.eqRefl e) (interval_radius (succ s) s M L (le_succ_self s) hSlope)).eqTrans
      ((scaled_radius e d F hF).eqTrans (radius_congr (by dsimp [e,d,A,harmonicSlope]; ipra_ring) (.eqRefl F)))
  have integer : Γ ⊢[PRAAx] floorLog ≐ radiusPoint (logNum M F n) F :=
    (interval_radius n one M L hn hLog).eqTrans
      (radius_congr (congrMonus (.eqRefl _) (congrAp2 (sumF LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.hB)
        (Common.mul_one_right M) (.eqRefl F))) (.eqRefl _))
  exact distance_congr slope integer (by unfold e; ipra_ring) (.eqRefl _) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowFloorLog
