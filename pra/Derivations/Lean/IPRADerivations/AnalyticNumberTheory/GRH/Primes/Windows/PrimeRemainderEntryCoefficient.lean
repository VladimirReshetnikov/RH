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

open ComplexLogarithmRemainder (oneCode code scale eval_re_code eval_im_code mul)
open GaussianRootAlgebra (equal_of_values re_mul im_mul re_scale im_scale re_one im_one)
open GaussianRationalHorner
  (ofGaussian ofGaussian_represents ofGaussian_canonical qmul_represents qmul_canonical represents_congr canonical_unique)
open GaussianRationalSyntheticDivision (rescale_to)
open StandardGaussianFiniteFolds (naturalPoint)

def normalizedWeight (j S : PTm n) : PTm n :=
  embed (fraction (pw S j) (pw (succ S) j))

/-- The original Dirichlet sample with its reciprocal integer factor removed,
as required when the harmonic arithmetic coefficient already includes it. -/
def normalizedSample (K E t : PTm n) : PTm n :=
  qmul (naturalPoint t) (weight K (succ E) E t)

ipra_subst normalizedWeight
  [RationalGaussianEmbedding.subst_embed,GaussianEuclideanDistanceName.subst_fraction]

ipra_subst normalizedSample
  [StandardGaussianFiniteFolds.naturalPoint,GaussianRationalHorner.subst_ofGaussian,
    ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,ComplexQuarticVariation.subst_weight]

private theorem normalized_sample_fraction (K E t : PTm n) :
    Γ ⊢[PRAAx] normalizedSample K E t ≐ embed (fraction (t*rootWeight K (succ E) E t) (unit K)) := by
  let w := rootWeight K (succ E) E t
  let D := unit K
  let a := code (ZT.ofNat t) (ZT.ofNat zero)
  let b := scale w oneCode
  let c := scale (t*w) oneCode
  have hD := unit_positive (Γ := Γ) K
  have pr := qmul_represents (naturalPoint t) (weight K (succ E) E t) a b one D
    (le_refl one) hD (ofGaussian_represents _ _ (le_refl one)) (ofGaussian_represents _ _ hD)
  have ps := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (one_mul D) pr
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (mul a b) c := by
    apply equal_of_values
    · simp only [a,b,c,re_mul,re_scale,re_one,im_scale,im_one,eval_re_code,eval_im_code,
        ZT.toZ_ofNat,Q.mk_mul,map_mul,Q.mk_zero,map_zero]
      ring
    · simp only [a,b,c,im_mul,re_scale,re_one,im_scale,im_one,eval_re_code,eval_im_code,
        ZT.toZ_ofNat,Q.mk_zero,map_zero]
      ring
  exact (canonical_unique _ _ c D (qmul_canonical _ _) (ofGaussian_canonical _ _ hD) hD
    (represents_congr (.eqRefl _) eq (.eqRefl _) ps) (ofGaussian_represents _ _ hD)).eqTrans
      (GaussianStirlingOddCoefficients.fraction_embed (t*w) D hD).eqSymm

private theorem normalized_enclosure (grid : Grid) (horizonTerm p : PTm 1) (x K P : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizonTerm p) x) (scalarAt horizonTerm x))
    (hPS : Γ ⊢[PRAAx] le P (scalarAt grid.denominator x))
    (hPK : Γ ⊢[PRAAx] le (P*scalarAt p x) (unit K)) :
    let j := crossing (primeHinge grid horizonTerm p) x
    let S := scalarAt grid.denominator x
    let E := pw (scalarAt grid.scale x) (num 3)
    let t := scalarAt p x
    let D := unit K
    let V := pw (succ S) j
    let A := (t*rootWeight K (succ E) E t)*V
    let B := D*pw S j
    Γ ⊢[PRAAx] le (P*A) (P*B+D*V) ⋏ le (P*B) (P*A+D*V) := by
  intro j S E t D V A B
  have h := PrimeRemainderGeometricHinge.prime_entry_dirichlet_weight grid horizonTerm p x K hS ha hp hj
  have low : Γ ⊢[PRAAx] le B (A+t*V) :=
    le_congr (.eqRefl _) (by dsimp only [A]; ipra_ring) h.andE₁
  have high : Γ ⊢[PRAAx] le (S*A) (S*B+B) :=
    le_congr (by dsimp only [A]; ipra_ring) (by dsimp only [B,S,D,j,unit]; ipra_ring) h.andE₂
  have cap : Γ ⊢[PRAAx] le B (D*V) := mul_le_mul_left D (pw_le_pw j (le_succ_self S))
  refine .andI ?_ ?_
  · refine .orE (le_total A B) ?_ ?_
    · exact le_trans (mul_le_mul_left P Prf.hyp0) (le_add_right _ _)
    · let Δ := le B A :: Γ
      let δ := monus A B
      have decomp : Δ ⊢[PRAAx] A ≐ B+δ := eq_add_of_le Prf.hyp0
      have balance : Δ ⊢[PRAAx] S*A ≐ S*δ+S*B :=
        (congrMul (.eqRefl _) decomp).eqTrans (by ipra_ring)
      have cost : Δ ⊢[PRAAx] le (S*δ) B :=
        le_of_add_le_add_right (c := S*B) (le_congr balance (add_comm _ _) high.wk)
      have fit : Δ ⊢[PRAAx] le (P*δ) (D*V) :=
        le_trans (mul_le_mul_right δ hPS.wk) (le_trans cost cap.wk)
      exact le_congr ((congrMul (.eqRefl _) decomp).eqTrans (mul_add _ _ _)).eqSymm
        (.eqRefl _) (add_le_add_left (P*B) fit)
  · have pay : Γ ⊢[PRAAx] le (P*(t*V)) (D*V) :=
      le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right V hPK)
    exact le_trans (le_congr (.eqRefl _) (mul_add _ _ _) (mul_le_mul_left P low))
      (add_le_add_left (P*A) pay)

/-- Compare the geometric entry with the normalized actual root weight.
The extra integer precision pays the removal of the reciprocal factor. -/
theorem normalized_weight_error (grid : Grid) (horizonTerm p : PTm 1) (x K P : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizonTerm p) x) (scalarAt horizonTerm x))
    (hP : Γ ⊢[PRAAx] le one P ⋏ le P (scalarAt grid.denominator x) ⋏ le (P*scalarAt p x) (unit K)) :
    let j := crossing (primeHinge grid horizonTerm p) x
    let S := scalarAt grid.denominator x
    let E := pw (scalarAt grid.scale x) (num 3)
    let t := scalarAt p x
    Γ ⊢[PRAAx] distanceBounded (normalizedSample K E t) (normalizedWeight j S) one P := by
  intro j S E t
  let u := t*rootWeight K (succ E) E t
  let v := pw S j
  let D := unit K
  let V := pw (succ S) j
  have hD := unit_positive (Γ := Γ) K
  have hV : Γ ⊢[PRAAx] le one V := pw_one_le (le_trans hS (le_succ_self S)) j
  have h := normalized_enclosure grid horizonTerm p x K P hS ha hp hj hP.andE₂.andE₁ hP.andE₂.andE₂
  have left : Γ ⊢[PRAAx] le (P*(u*V)) (P*(v*D)+D*V) :=
    le_congr (.eqRefl _) (congrAdd (congrMul (.eqRefl _) (mul_comm D v)) (.eqRefl _)) h.andE₁
  have right : Γ ⊢[PRAAx] le (P*(v*D)) (P*(u*V)+V*D) :=
    le_congr (congrMul (.eqRefl _) (mul_comm D v)) (congrAdd (.eqRefl _) (mul_comm D V)) h.andE₂
  have rr := RationalValueBounds.radius_of_upper _ _ _ _
    (fraction_upper u v D V P hD hV left) (fraction_upper v u V D P hV hD right)
  exact distance_congr (normalized_sample_fraction K E t).eqSymm (.eqRefl _)
    (.eqRefl _) (.eqRefl _) (RationalGaussianNameEmbedding.distance_from_radius _ _ _ _ hP.andE₁ rr)

private theorem normalized_weight_bound (j S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (normalizedWeight j S) one one := by
  let U := pw S j
  let V := pw (succ S) j
  have hV : Γ ⊢[PRAAx] le one V := pw_one_le (le_trans hS (le_succ_self S)) j
  have raw := GaussianRationalMetric.bounded_of_same_denominator hV
    (embed_from_representation _ _ _ (fraction_represents U V hV))
    (le_congr (GaussianDominantPairAlgebra.radius_numerator_norm U).eqSymm (.eqRefl _) (le_refl (U*U)))
  exact bounded_radius_mono _ _ _ _ _ hV (le_refl _)
    (le_congr (Common.mul_one_right U).eqSymm (one_mul V).eqSymm (pw_le_pw j (le_succ_self S))) raw

/-- The normalized entry error retains the sampled log power, with the
factor 1/n left entirely in the original harmonic multiplier. -/
theorem normalized_coefficient_error
    (grid : Grid) (horizonTerm p : PTm 1) (x K P l L T k : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hpT : Γ ⊢[PRAAx] le (scalarAt p x) (pw two T))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizonTerm p) x) (scalarAt horizonTerm x))
    (hP : Γ ⊢[PRAAx] le one P ⋏ le P (scalarAt grid.denominator x) ⋏ le (P*scalarAt p x) (unit K))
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
      (qmul (normalizedSample K E t) (power u k)) (qmul (normalizedWeight j s) (power v k))
      (pw T k*D+budget (T+two) A k*P) (P*D) := by
  intro j s a E C t u v A D
  let w := normalizedSample K E t
  let g := normalizedWeight j s
  let M := budget (T+two) A k
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hS (unit_positive l)
  have hPD : Γ ⊢[PRAAx] le one (P*D) := positive_product _ _ hP.andE₁ hD
  have wError : Γ ⊢[PRAAx] distanceBounded w g one P :=
    normalized_weight_error grid horizonTerm p x K P hS ha hp hj hP
  have lError : Γ ⊢[PRAAx] distanceBounded (power u k) (power v k) M D :=
    prime_entry_log_power_error grid horizonTerm p x l L T k hS hp hpT hj hL hStep hObs
  have uBound : Γ ⊢[PRAAx] bounded (power u k) (pw T k) one :=
    bounded_power_integer u T k (NonprincipalHarmonicLogDyadicBound.log_sample_bounded (clock l) t T hp hpT)
  have gBound := normalized_weight_bound j s hS
  have wScaled := GaussianRationalDistanceOrder.distance_radius_scale hP.andE₁ hD wError
  have lScaled := GaussianRationalDistanceOrder.distance_radius_scale hD hP.andE₁ lError
  have lFixed := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm D P) lScaled
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (GaussianNameArithmetic.product_distance _ _ _ _ _ _ _ _ _ hPD wScaled lFixed uBound gBound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEntryCoefficient
