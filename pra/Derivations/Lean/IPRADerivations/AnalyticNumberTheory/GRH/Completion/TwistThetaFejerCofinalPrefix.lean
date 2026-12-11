import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerCofinalGaussian
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerGaussianMean
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFourierModeClock

/-! A fixed reciprocal Gaussian Fourier prefix approximates the actual
seam, with no remaining Cesàro averaging. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCofinalPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianCyclicRootChord (denominator denominator_positive)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierModeDecay (referenceCap reference_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (weight subst_weight)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaFejerCesaro (bilateral prefixBody)
open TwistThetaFejerCofinalGaussian (gaussianCesaro cofinal_gaussian_cesaro)
open TwistThetaFejerCofinalInputs (head collar modes accuracy)
open TwistThetaFejerCofinalSeam (gaussianGrid scheduledSeam)
open TwistThetaFejerCyclicSupport (farWeightNumerator)
open TwistThetaFejerFixedHead (headNorm)
open TwistThetaFejerGaussianMean (gaussian_mean_close headCost)
open TwistThetaFourierModeClock (mode_clock_paid)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaPeriodizedCofinalModels (body data scheduledData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def reciprocalHead (t c d : PTm n) : PTm n := succ (num 16*c*referenceCap c d*unit t)

def tolerance (t c d : PTm n) : PTm n :=
  let N := reciprocalHead t c d
  exponent (N+N*headCost (referenceCap c d) N) t

def reciprocalPrefix (t c d x : PTm n) : PTm n :=
  let a := tolerance t c d
  let J := modes a c d
  bilateral body (reciprocalHead t c d) (scheduledData (accuracy a c d) J c d x)

private theorem modes_cover_units (t c d : PTm n) :
    Γ ⊢[PRAAx] le (unit t) (modes t c d) := by
  let H := collar t c d
  let N := head t d
  let W : PTm n := pw (num 3) (num 8)
  let J := (W+two)*((two*denominator H)*W)
  let A := headNorm N d
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_succ _
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ _
  have hW : Γ ⊢[PRAAx] le one W := GaussianPolynomialPerturbation.power_positive _ _ (by ipra_le 2)
  have hA : Γ ⊢[PRAAx] le one A := by
    unfold A headNorm
    ipra_le 3+4*sl hN+16*𝔞 d
  have hJ : Γ ⊢[PRAAx] le one J := positive_product _ _ (le_trans hW (le_add_right _ _))
    (positive_product _ _ (positive_product _ _ Common.one_le_two (denominator_positive H hH)) hW)
  have hR := positive_product (Γ := Γ) (J*J) (two*A) (positive_product _ _ hJ hJ)
    (positive_product _ _ Common.one_le_two hA)
  exact le_trans (le_congr (one_mul (unit t)) (.eqRefl _) (mul_le_mul_right (unit t) hR)) (le_succ_self _)

/-- The actual full rational Gaussian seam and an unweighted
reciprocal Fourier prefix have distance at most twelve dyadic units. -/
theorem cofinal_gaussian_prefix (t c d x y : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] distanceBounded (scheduledSeam (tolerance t c d) c d x) (reciprocalPrefix t c d x)
      (num 12) (unit t) := by
  let N := reciprocalHead t c d
  let a := tolerance t c d
  let J := modes a c d
  let L := monus J N
  let g := gaussianGrid a c d x
  let q := g.clock
  let h := TwistThetaPeriodizedCofinalFourier.piClock (accuracy a c d) J c d x
  let b := piDenominator h
  let e := two*piNumerator h
  let Z := initialReference g.cutoff c d
  let A := referenceCap c d
  let V := unit t
  let D := d*N
  let B := num 16*c*A
  let H := headCost A N
  let z := data q e b c d Z
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ _
  have hJ : Γ ⊢[PRAAx] le one J := Common.one_le_succ _
  have hD := positive_product (Γ := Γ) d N hd hN
  have U := unit_positive (Γ := Γ) t
  have hcost : Γ ⊢[PRAAx] le ((N+N*H)*V) (unit a) := query_budget _ _
  have hM := modes_cover_units (Γ := Γ) a c d
  have before : Γ ⊢[PRAAx] le N J := by
    have h : Γ ⊢[PRAAx] le N ((N+N*H)*V) := by ipra_le 𝔞 N*sl U+𝔞 N*𝔞 H*𝔞 V
    exact le_trans h (le_trans hcost hM)
  have hHead : Γ ⊢[PRAAx] le (N*H*V) J := by
    have h : Γ ⊢[PRAAx] le (N*H*V) ((N+N*H)*V) := by ipra_le 𝔞 N*𝔞 V
    exact le_trans h (le_trans hcost hM)
  have hTail : Γ ⊢[PRAAx] le (B*V) D := by
    have eq : N = succ (B*V) := rfl
    exact le_trans (le_succ_self _) (le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N hd))
  have shape : Γ ⊢[PRAAx] J ≐ N+L := eq_add_of_le before
  have hL : Γ ⊢[PRAAx] le L J := le_congr (.eqRefl _) shape.eqSymm (le_add_left _ _)
  have hb : Γ ⊢[PRAAx] le one b := (pi_guard h).andE₁
  have he : Γ ⊢[PRAAx] le b e := by
    have low : Γ ⊢[PRAAx] le (two*b) (piNumerator h) := (pi_guard h).andE₂
    unfold e
    ipra_le 3*𝔞 b+2*sl low
  have hour : Γ ⊢[PRAAx] le (two*d*((N+L)*(N+L))) (unit q) :=
    le_congr (congrMul (.eqRefl _) (congrMul shape shape)) (.eqRefl _)
      (mode_clock_paid (accuracy a c d) J c d x hd)
  have mean := gaussian_mean_close q e b c d Z A N L hb he hc hd hN hour (reference_bound g.cutoff c d hc hd)
  have cost : Γ ⊢[PRAAx] le ((N*(H*D)+L*B)*V) (two*((N+L)*D)) := by
    have j : Γ ⊢[PRAAx] le (N*H*V) (N+L) := le_congr (.eqRefl _) shape hHead
    have l : Γ ⊢[PRAAx] le L (N+L) := le_congr (.eqRefl _) shape hL
    ipra_le 𝔞 D*sl j+𝔞 L*sl hTail+𝔞 D*sl l
  have hSum := positive_product (Γ := Γ) (N+L) D (le_trans hN (le_add_right N L)) hD
  have compared := distance_radius_mono _ _ _ _ _ _ hSum U cost mean
  have weights : Γ ⊢[PRAAx] weight one one J ≐ weight one one (N+L) := by
    ipra_congr (weight one one (var 0) : PTm 1) with [shape] using [subst_weight]
  have read : Γ ⊢[PRAAx] gaussianCesaro a c d x ≐ qmul (weight one one (N+L)) (sum (prefixBody body) (N+L) z) :=
    qmul_congr weights (sum_index_congr (prefixBody body) shape (.eqRefl z))
  have first := cofinal_gaussian_cesaro a c d x y hc hd
  have late : Γ ⊢[PRAAx] le t a := le_add_right _ _
  have widened := distance_radius_mono _ _ _ _ _ _ (unit_positive a) U
    (mul_le_mul_left (num 10) (dyadic_monotone _ _ late)) first
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ U widened (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) compared))

#print axioms cofinal_gaussian_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCofinalPrefix
