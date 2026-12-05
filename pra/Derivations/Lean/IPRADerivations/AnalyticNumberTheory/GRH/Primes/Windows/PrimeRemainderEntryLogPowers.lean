import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicEntryReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.Analysis.Names.Arithmetic.RationalGaussianNameEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-! Pay all numerical powers of the logarithm at the actual geometric
entry row and original harmonic mesh, with an explicit radius. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEntryLogPowers

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (crossing primeHinge)
open CenteredGeometricPrimeMoment (harmonicSlope)
open PrimeRemainderHarmonicEntryReadback (mesh prime_entry_harmonic_slope_error)
open RationalHarmonicInterval (horizon)
open GaussianHarmonicLogarithmName (clock)
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianEuclideanDistanceName (fraction)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianRationalPowerDifference (budget power_distance_bound bounded_sum_one)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded qsub distanceBounded)
open GaussianRationalReciprocal (power bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem embed_real_again (q : PTm n) :
    Γ ⊢[PRAAx] embed (fstT (embed q)) ≐ embed q := by
  refine (embed_congr (fst_pair _ _)).eqTrans ?_
  exact Common.congrPairT (RationalNormalForm.normalize_fixed_point _
    (RationalArithmetic.recode_guard q)) (.eqRefl _)

/-- The sampled logarithm and the geometric entry logarithm share a paid
comparison and an integer radius at the same clocks. -/
theorem prime_entry_log_sample_comparison
    (grid : Grid) (horizonTerm p : PTm 1) (x l L T : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hpT : Γ ⊢[PRAAx] le (scalarAt p x) (pw two T))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizonTerm p) x) (scalarAt horizonTerm x))
    (hL : Γ ⊢[PRAAx] le (horizon (succ (scalarAt grid.denominator x)) (scalarAt grid.denominator x) (mesh l)) L)
    (hStep : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)) (scalarAt grid.denominator x))
    (hObs : Γ ⊢[PRAAx] le
      (two+two*(pw (scalarAt grid.scale x) (num 3)*crossing (primeHinge grid horizonTerm p) x)) (unit l)) :
    let j := crossing (primeHinge grid horizonTerm p) x
    let s := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let E := pw a (num 3)
    let C := harmonicSlope a s (mesh l) L
    let u := ComplexPhase.logSample (clock l) (scalarAt p x)
    let v := embed (fraction (j*C) (fact L))
    let A := E*unit l+(two+two*(E*j))*s
    let D := s*unit l
    Γ ⊢[PRAAx] distanceBounded u v A D ⋏ bounded u T one ⋏ bounded v (T+two) one := by
  intro j s a E C u v A D
  have hU := unit_positive (Γ := Γ) l
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hS hU
  have radius := prime_entry_harmonic_slope_error grid horizonTerm p x l L hS hp hj hL
  have near : Γ ⊢[PRAAx] distanceBounded u v A D :=
    distance_congr (embed_real_again _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (RationalGaussianNameEmbedding.distance_from_radius _ _ _ _ hD radius)
  have logBound : Γ ⊢[PRAAx] bounded u T one :=
    NonprincipalHarmonicLogDyadicBound.log_sample_bounded (clock l) (scalarAt p x) T hp hpT
  have total : Γ ⊢[PRAAx] le A (two*D) :=
    le_congr (.eqRefl _) (by dsimp only [D]; ipra_ring)
      (add_le_add₂ (mul_le_mul_right (unit l) hStep) (mul_le_mul_right s hObs))
  have difference : Γ ⊢[PRAAx] bounded (qsub v u) two one :=
    bounded_radius_mono _ _ _ _ _ hD (le_refl one)
      (le_congr (Common.mul_one_right A).eqSymm (.eqRefl _) total)
      (distance_symmetric u v A D hD near)
  have hv : Γ ⊢[PRAAx] bounded v (T+two) one :=
    bound_congr (GaussianRationalLinearProduct.add_sub_right u v
      (RationalGaussianEmbedding.embed_canonical _)) (.eqRefl _) (.eqRefl _)
      (bounded_sum_one logBound difference)
  exact .andI near (.andI logBound hv)

/-- At any positive prime-power input, the kth log power used by the actual
sampler can be replaced by the power of the first geometric row's harmonic
logarithm. The cap grows with the integer input's logarithm bound. -/
theorem prime_entry_log_power_error
    (grid : Grid) (horizonTerm p : PTm 1) (x l L T k : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hpT : Γ ⊢[PRAAx] le (scalarAt p x) (pw two T))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizonTerm p) x) (scalarAt horizonTerm x))
    (hL : Γ ⊢[PRAAx] le (horizon (succ (scalarAt grid.denominator x)) (scalarAt grid.denominator x) (mesh l)) L)
    (hStep : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)) (scalarAt grid.denominator x))
    (hObs : Γ ⊢[PRAAx] le
      (two+two*(pw (scalarAt grid.scale x) (num 3)*crossing (primeHinge grid horizonTerm p) x)) (unit l)) :
    let j := crossing (primeHinge grid horizonTerm p) x
    let s := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let E := pw a (num 3)
    let C := harmonicSlope a s (mesh l) L
    let u := ComplexPhase.logSample (clock l) (scalarAt p x)
    let v := embed (fraction (j*C) (fact L))
    let A := E*unit l+(two+two*(E*j))*s
    let D := s*unit l
    Γ ⊢[PRAAx] distanceBounded (power u k) (power v k) (budget (T+two) A k) D := by
  intro j s a E C u v A D
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hS (unit_positive l)
  have source := prime_entry_log_sample_comparison grid horizonTerm p x l L T
    hS hp hpT hj hL hStep hObs
  exact power_distance_bound u v (T+two) A D k hD
    (bounded_radius_mono_one (le_add_right T two) source.andE₂.andE₁) source.andE₂.andE₂ source.andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEntryLogPowers
