import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOmittedSpatialPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenBilateralGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRationalPhaseRetime

/-! Changing the frozen phase to the original Fourier grid's evaluation
radius and aligning its endpoints preserves the uniform quadrature. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenOriginalGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianFourierAlignedSpatialGrid (uniformBody uniformData uniform_at subst_uniformData)
open GaussianFourierOmittedSpatialPrefix (uniformMass observation_bound_six)
open GaussianFourierPhaseIncrement (phase)
open GaussianFourierProductCell (observation)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono norm_from_distance_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalRiemannRefinement (weight_bound)
open GaussianRationalRiemannRefinement renaming weight → meshWeight
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReconstructionRoots (distance_triangle)
open QSumTactics (qsum_distance_add_same qsum_distance_bounded)
open TwistThetaFrozenBilateralGrid (rowBody row_at bilateral_grid_error)
open TwistThetaFrozenSpatialQuadrature (sampleAt data subst_data)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaRationalPhaseRetime (rational_phase_retime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def frequencyNumerator (h j : PTm n) : PTm n := j*(two*piNumerator h)

ipra_subst frequencyNumerator [two, piNumerator, GaussianGammaHalfPiName.meshAt, GaussianGammaHalfPiName.meshIndex,
  GaussianGammaHalfPiName.orderAt, GaussianGammaHalfPiName.orderIndex, GaussianGammaHalfPiName.clearing, WallisFinite.Dm,
  BaselQuadrature.Q]

/-- Retime a single frozen phase observation to the cofinal Fourier grid. -/
theorem sample_distance (negative : Bool) (q h c d P j K x R i : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] le i (P*K))
    (cap : Γ ⊢[PRAAx] le (frequencyNumerator h j*K) (R*piDenominator h)) :
    Γ ⊢[PRAAx] distanceBounded (sampleAt negative q h c d P j K x i)
      (observation negative q R (frequencyNumerator h j) (piDenominator h) i P c d) (num 4) (unit q) := by
  let G := piNumerator h
  let B := piDenominator h
  let k := frequencyNumerator h j
  have full : Γ ⊢[PRAAx] le (two*(j*i)) ((two*(j*K))*P) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (two*j) hi)
  have read : Γ ⊢[PRAAx] (two*(j*i))*G ≐ k*i := by unfold k frequencyNumerator G; ipra_ring
  have upper : Γ ⊢[PRAAx] le ((two*(j*i))*G) (R*(P*B)) := by
    have capP : Γ ⊢[PRAAx] le (k*(P*K)) (R*(P*B)) :=
      le_congr (by ipra_ring) (by unfold B; ipra_ring) (mul_le_mul_right P cap)
    exact le_congr read.eqSymm (.eqRefl _) (le_trans (mul_le_mul_left k hi) capP)
  have pos := positive_product (Γ := Γ) d (P*P) hd (positive_product _ _ hP hP)
  have raw := distance_mul_left_one (unit_positive q) (observation_bound q (c*(i*i)) (d*(P*P)) pos)
    (rational_phase_retime negative q h (two*(j*i)) P (two*(j*K)) x R hP full upper)
  have readPhase : Γ ⊢[PRAAx] phase negative q R ((two*(j*i))*G) (P*B) ≐ phase negative q R (k*i) (B*P) := by
    ipra_congr (phase negative (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q, .eqRefl R, read, by ipra_ring] using [phase]
  exact distance_congr (.eqRefl _) (qmul_congr (.eqRefl _) readPhase) (by ipra_ring) (.eqRefl _) raw

/-- The frozen phase observation has a uniform compact norm bound. -/
theorem sample_endpoint_bound (negative : Bool) (q h c d P j K x R i : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] le one R)
    (hi : Γ ⊢[PRAAx] le i (P*K)) (cap : Γ ⊢[PRAAx] le (frequencyNumerator h j*K) (R*piDenominator h)) :
    Γ ⊢[PRAAx] bounded (sampleAt negative q h c d P j K x i) (num 10) one := by
  let U := unit q
  have hU := unit_positive (Γ := Γ) q
  have orig := observation_bound_six negative q R (frequencyNumerator h j) (piDenominator h) P K c d i
    hR (pi_guard h).andE₁ hP hd hi cap
  have large := bounded_radius_mono _ _ _ (num 6*U) U (le_refl one) hU (le_of_eq_add (d := zero) (by ipra_ring)) orig
  have raw := norm_from_distance_same hU (sample_distance negative q h c d P j K x R i hP hd hi cap) large
  have payment : Γ ⊢[PRAAx] le ((num 4+num 6*U)*one) (num 10*U) := by ipra_le 4*sl hU
  exact bounded_radius_mono _ _ _ _ _ hU (le_refl one) payment raw

private theorem row_distance (negative : Bool) (q h c d P j K x R : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le (frequencyNumerator h j*K) (R*piDenominator h)) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowBody negative) (P*K) (data q h c d P j K x))
      (sum (uniformBody negative) (P*K) (uniformData q R (frequencyNumerator h j) (piDenominator h) P c d))
      ((P*K)*num 4) (unit q) := by
  apply qsum_distance_bounded _ _ _ _ _ _ _ (unit_positive q)
  ipra_enter [hi] with [hP, hd, cap] using [Syn.shift, subst_data, subst_uniformData, subst_frequencyNumerator, unit,
    piDenominator, GaussianArctangentDivisionAngles.quarterDenominator, GaussianGammaHalfPiName.meshAt,
    GaussianGammaHalfPiName.meshIndex, GaussianGammaHalfPiName.orderAt, GaussianGammaHalfPiName.orderIndex,
    GaussianGammaHalfPiName.clearing, WallisFinite.Dm, BaselQuadrature.Q, PTm.subst_mul]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  exact distance_congr (row_at negative (sh q) (sh h) (sh c) (sh d) (sh P) (sh j) (sh K) (sh x) i).eqSymm
    (uniform_at negative (sh q) (sh R) (frequencyNumerator (sh h) (sh j)) (piDenominator (sh h)) (sh P) (sh c) (sh d) i).eqSymm
    (.eqRefl _) (.eqRefl _) (sample_distance negative (sh q) (sh h) (sh c) (sh d) (sh P) (sh j) (sh K) (sh x) (sh R) i
      hP hd (le_of_lt hi) cap)

/-- Retime both phase halves to the cofinal Fourier grid. The error is
one endpoint cell and a clock error proportional to the interval length. -/
theorem frozen_to_uniform (q h c d P j K x R : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] le one R)
    (cap : Γ ⊢[PRAAx] le (frequencyNumerator h j*K) (R*piDenominator h)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (meshWeight one one P) (sum TwistThetaFrozenSpatialQuadrature.body (P*K) (data q h c d P j K x)))
      (uniformMass q R (frequencyNumerator h j) (piDenominator h) P K c d)
      (num 20*unit q+num 8*K*P) (P*unit q) := by
  let U := unit q
  let k := frequencyNumerator h j
  let b := piDenominator h
  let m := meshWeight one one P
  let N := P*K
  let y := uniformData q R k b P c d
  let hU := unit_positive (Γ := Γ) q
  have endpoints := bilateral_grid_error q h c d P j K x (num 10) (num 10) hP
    (sample_endpoint_bound true q h c d P j K x R N hP hd hR (le_refl _) cap)
    (sample_endpoint_bound true q h c d P j K x R zero hP hd hR (zero_le _) cap)
  have hW := positive_product (Γ := Γ) one P (le_refl one) hP
  have scaled := distance_mul_left hW hU (weight_bound one one P (le_refl one) hP)
    (qsum_distance_add_same hU (row_distance false q h c d P j K x R hP hd cap)
      (row_distance true q h c d P j K x R hP hd cap))
  have right : Γ ⊢[PRAAx] distanceBounded
      (qmul m (qadd (sum (rowBody false) N (data q h c d P j K x)) (sum (rowBody true) N (data q h c d P j K x))))
      (uniformMass q R k b P K c d) (num 8*K) U := by
    refine distance_radius_mono _ _ (one*(P*K*num 4+P*K*num 4)) (one*P*unit q) _ _
      (positive_product _ _ hW hU) hU (le_of_eq_add (d := zero) (by ipra_ring)) ?_
    exact distance_congr (.eqRefl _) (qmul_add m (sum (uniformBody false) N y) (sum (uniformBody true) N y))
      (.eqRefl _) (.eqRefl _) scaled
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle _ _ _ _ _ _ _ hP hU endpoints right)

#print axioms frozen_to_uniform

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenOriginalGrid
