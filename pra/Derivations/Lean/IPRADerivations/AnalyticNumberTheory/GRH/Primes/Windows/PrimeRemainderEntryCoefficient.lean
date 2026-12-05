import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEntryLogPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticVariation

/-! A single finite error for the weight and logarithm power of each
coefficient charged at the geometric entry row. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEntryCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (crossing primeHinge prime_entry_dirichlet_error)
open CenteredGeometricPrimeMoment (harmonicSlope)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderEntryLogPowers (prime_entry_log_power_error)
open RationalHarmonicInterval (horizon)
open GaussianHarmonicLogarithmName (clock)
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalGaussianEmbedding (embed embed_from_representation)
open GaussianRationalHorner (qmul qadd positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (power bound_congr bounded_product_one_left bounded_product_one_right)
open GaussianRationalPowerDifference (budget bounded_power_integer bounded_sum_same product_difference)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open ComplexQuarticVariation (weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entryWeight (j S N : PTm n) : PTm n :=
  embed (fraction (pw S j) (N*pw (succ S) j))

private theorem fraction_upper (x y A B P : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] le (P*(x*B)) (P*(y*A)+A*B)) :
    Γ ⊢[PRAAx] RationalValueBounds.upper (fraction x A) (fraction y B) one P := by
  have e := natEq (eq_add_of_le h)
  apply RationalCubeInfimumIntervals.upper_of_representations _ _ (ZT.ofNat x) (ZT.ofNat y) A B one P hA hB
    (fraction_represents _ _ hA) (fraction_represents _ _ hB)
  apply zle_of_toZ (monus (P*(y*A)+A*B) (P*(x*B)))
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_sub]
  ipra_simps
  linear_combination -e

theorem entry_weight_near_sample (grid : Grid) (horizonTerm p : PTm 1) (x K P : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizonTerm p) x) (scalarAt horizonTerm x))
    (hP : Γ ⊢[PRAAx] le one P ⋏ le P (scalarAt grid.denominator x) ⋏ le P (unit K)) :
    let j := crossing (primeHinge grid horizonTerm p) x
    let S := scalarAt grid.denominator x
    let E := pw (scalarAt grid.scale x) (num 3)
    let N := scalarAt p x
    Γ ⊢[PRAAx] distanceBounded (weight K (succ E) E N) (entryWeight j S N) one P := by
  intro j S E N
  let xg := pw S j
  let V := pw (succ S) j
  let R := N*V
  let D := unit K
  let w := rootWeight K (succ E) E N
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ hp (pw_one_le (le_trans hS (le_succ_self S)) j)
  have hD : Γ ⊢[PRAAx] le one D := unit_positive K
  have q : Γ ⊢[PRAAx] le (P*(D*xg)) (P*(w*N*V)+D*N*V) ⋏
      le (P*(w*N*V)) (P*(D*xg)+D*N*V) :=
    prime_entry_dirichlet_error grid horizonTerm p x K P hS ha hp hj hP.andE₂
  have left : Γ ⊢[PRAAx] le (P*(w*R)) (P*(xg*D)+D*R) :=
    le_congr (by dsimp only [R]; ipra_ring) (by dsimp only [R]; ipra_ring) q.andE₂
  have right : Γ ⊢[PRAAx] le (P*(xg*D)) (P*(w*R)+R*D) :=
    le_congr (by ipra_ring) (by dsimp only [R]; ipra_ring) q.andE₁
  have signed := RationalValueBounds.radius_of_upper _ _ _ _
    (fraction_upper w xg D R P hD hR left) (fraction_upper xg w R D P hR hD right)
  have metric := RationalGaussianNameEmbedding.distance_from_radius _ _ _ _ hP.andE₁ signed
  exact distance_congr (GaussianStirlingOddCoefficients.fraction_embed w D hD) (.eqRefl _)
    (.eqRefl _) (.eqRefl _) metric

private theorem entry_weight_bound (j S N : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (entryWeight j S N) one one := by
  let a := pw S j
  let V := pw (succ S) j
  let B := N*V
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ hN (pw_one_le (le_trans hS (le_succ_self S)) j)
  have top : Γ ⊢[PRAAx] le a B := le_trans (pw_le_pw j (le_succ_self S))
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right V hN))
  have raw := GaussianRationalMetric.bounded_of_same_denominator hB
    (embed_from_representation _ _ _ (fraction_represents a B hB))
    (le_congr (GaussianDominantPairAlgebra.radius_numerator_norm a).eqSymm (.eqRefl _) (le_refl (a*a)))
  exact bounded_radius_mono _ _ _ _ _ hB (le_refl _) (le_congr (Common.mul_one_right a).eqSymm (one_mul B).eqSymm top) raw

/-- Compare the actual rounded Dirichlet coefficient with the geometric
entry coefficient at every numerical logarithm order, at a common denominator. -/
theorem entry_coefficient_error
    (grid : Grid) (horizonTerm p : PTm 1) (x K P l L T k : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hpT : Γ ⊢[PRAAx] le (scalarAt p x) (pw two T))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizonTerm p) x) (scalarAt horizonTerm x))
    (hP : Γ ⊢[PRAAx] le one P ⋏ le P (scalarAt grid.denominator x) ⋏ le P (unit K))
    (hL : Γ ⊢[PRAAx] le (horizon (succ (scalarAt grid.denominator x)) (scalarAt grid.denominator x) (mesh l)) L)
    (hStep : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)) (scalarAt grid.denominator x))
    (hObs : Γ ⊢[PRAAx] le
      (two+two*(pw (scalarAt grid.scale x) (num 3)*crossing (primeHinge grid horizonTerm p) x)) (unit l)) :
    let j := crossing (primeHinge grid horizonTerm p) x
    let s := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let E := pw a (num 3)
    let C := harmonicSlope a s (mesh l) L
    let t := scalarAt p x
    let u := ComplexPhase.logSample (clock l) t
    let v := embed (fraction (j*C) (fact L))
    let A := E*unit l+(two+two*(E*j))*s
    let D := s*unit l
    Γ ⊢[PRAAx] distanceBounded
      (qmul (weight K (succ E) E t) (power u k)) (qmul (entryWeight j s t) (power v k))
      (pw T k*D+budget (T+two) A k*P) (P*D) := by
  intro j s a E C t u v A D
  let w := weight K (succ E) E t
  let g := entryWeight j s t
  let M := budget (T+two) A k
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hS (unit_positive l)
  have hPD : Γ ⊢[PRAAx] le one (P*D) := positive_product _ _ hP.andE₁ hD
  have wError : Γ ⊢[PRAAx] distanceBounded w g one P :=
    entry_weight_near_sample grid horizonTerm p x K P hS ha hp hj hP
  have lError : Γ ⊢[PRAAx] distanceBounded (power u k) (power v k) M D :=
    prime_entry_log_power_error grid horizonTerm p x l L T k hS hp hpT hj hL hStep hObs
  have uBound : Γ ⊢[PRAAx] bounded (power u k) (pw T k) one :=
    bounded_power_integer u T k (NonprincipalHarmonicLogDyadicBound.log_sample_bounded (clock l) t T hp hpT)
  have gBound := entry_weight_bound j s t hS hp
  have A₁ : Γ ⊢[PRAAx] bounded (qmul (qsub w g) (power u k)) (pw T k) P :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one_right hP.andE₁ wError uBound)
  have A₂ : Γ ⊢[PRAAx] bounded (qmul g (qsub (power u k) (power v k))) M D :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one_left hD gBound lError)
  have r₁ := bounded_radius_mono _ _ _ (pw T k*D) (P*D) hP.andE₁ hPD
    (le_of_eq_add (d := zero) (by ipra_ring)) A₁
  have r₂ := bounded_radius_mono _ _ _ (M*P) (P*D) hD hPD
    (le_of_eq_add (d := zero) (by ipra_ring)) A₂
  exact bound_congr (product_difference w g (power u k) (power v k)).eqSymm
    (.eqRefl _) (.eqRefl _) (bounded_sum_same _ _ _ _ _ hPD r₁ r₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEntryCoefficient
