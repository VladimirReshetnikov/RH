import IPRADerivations.Analysis.Beta.EulerProducts.GaussianBetaFiniteEulerComparison
import IPRADerivations.Analysis.Gamma.Names.Input.GaussianGammaRightHalfPlane

/-!
# Cofinal original beta quadrature converges to the original Gamma name

The finite beta quadrature is compared to the finite Euler reciprocal
at an intermediate precision. The original C15 rate then compares
the reciprocal to the original right-half-plane Gamma observation.
The degree, mesh and evaluation precision have explicit sufficient
thresholds, with no restriction on the requested Gamma precision.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBetaFiniteGammaComparison

open_ipra
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaEulerInverseConvergence (coefficientNumerator coefficientDenominator)
open GaussianGammaReciprocalInverse (gammaF gammaData lambda_positive)
open GaussianGammaEulerReciprocalInverse (eulerF eulerData)
open GaussianBetaFiniteEulerComparison (observation slack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (z R B A : PTm n) : Fm PTm n :=
  GaussianEulerLowerPowerCoefficients.source z R B A ⋏ le one R
def minimumDegree (t R A : PTm n) : PTm n :=
  two*R+GaussianGammaPerturbationExponent.numerator R+coefficientNumerator R A*unit (slack t)
def minimumCells (t z R B A N : PTm n) : PTm n :=
  GaussianBetaFiniteEulerComparison.minimumCells (slack t) z R B A N
def minimumPrecision (t z R B A N M : PTm n) : PTm n :=
  GaussianBetaFiniteEulerComparison.minimumPrecision (slack t) z R B A N M

theorem degree_budgets (t R A N : PTm n) (h : Γ ⊢[PRAAx] le (minimumDegree t R A) N) :
    Γ ⊢[PRAAx] le (two*R) N ⋏
      le (GaussianGammaPerturbationExponent.numerator R) N ⋏
      le (coefficientNumerator R A*unit (slack t)) N :=
  let L := two*R; let C := GaussianGammaPerturbationExponent.numerator R; let D := coefficientNumerator R A*unit (slack t)
  .andI (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) h)
    (.andI (le_trans (le_congr (.eqRefl _) (by dsimp only [minimumDegree,L,C,D]; ipra_ring) (le_add_right C (L+D))) h)
      (le_trans (le_congr (.eqRefl _) (by dsimp only [minimumDegree,L,C,D]; ipra_ring) (le_add_right D (L+C))) h))

/-- Compare any actual point within two observation units of the
original finite Euler reciprocal to the original Gamma observation. -/
theorem from_finite_euler_error (t q z R B A N Q : PTm n)
    (h : Γ ⊢[PRAAx] source z R B A) (hN : Γ ⊢[PRAAx] le (minimumDegree t R A) N)
    (near : Γ ⊢[PRAAx] distanceBounded Q
      (ap2 eulerF (slack t) (eulerData z R B A N)) two (unit (slack t))) :
    Γ ⊢[PRAAx] distanceBounded Q (ap2 gammaF q (gammaData z R B A)) (unit t+unit q) (unit t*unit q) := by
  let j := slack t; let U := unit j; let V := unit q; let D := coefficientDenominator R one N
  let S := coefficientNumerator R A; let X := ap2 eulerF j (eulerData z R B A N); let Y := ap2 gammaF q (gammaData z R B A)
  have degree := degree_budgets t R A N hN
  have hU := unit_positive (Γ := Γ) j; have hV := unit_positive (Γ := Γ) q
  have hUV : Γ ⊢[PRAAx] le one (U*V) := positive_product _ _ hU hV
  have square := positive_product _ _ (lambda_positive R one A (le_refl one) h.andE₁.andE₁).andE₁ (lambda_positive R one A (le_refl one) h.andE₁.andE₁).andE₁
  have units : Γ ⊢[PRAAx] U ≐ num 4*unit t :=
    (pw_succ two (succ t)).eqTrans ((congrMul (pw_succ two t) (.eqRefl _)).eqTrans (by unfold unit; ipra_ring))
  exact distance_radius_mono _ _ _ _ (unit t+V) (unit t*V) hUV (positive_product _ _ (unit_positive t) hV)
    (le_congr (congrMul (congrAdd (.eqRefl _) (congrAdd (.eqRefl _) units)) (.eqRefl _)).eqSymm
      (congrMul (.eqRefl _) (congrMul units (.eqRefl _))).eqSymm (le_of_eq_add (d := zero) (by ipra_ring)))
    (distance_triangle_same Q X Y (two*V) (two*V+U) (U*V) hUV
      (distance_radius_mono _ _ _ _ (two*V) (U*V) hU hUV (le_of_eq_add (d := zero) (by ipra_ring)) near)
      (distance_radius_mono _ _ _ _ (two*V+U) (U*V)
        (positive_product _ _ (positive_product _ _ (positive_product _ _ square
          (GaussianBetaFiniteEulerComparison.degree_positive z R B A N (.andI h.andE₁ (.andI h.andE₂ degree.andE₁)))) hU) hV) hUV
        (le_congr (by dsimp only [GaussianNamedInverseRate.rateNumerator,coefficientDenominator,U,V,D,j]; ipra_ring)
          (by dsimp only [GaussianNamedInverseRate.rateDenominator,coefficientDenominator,U,V,D,j]; ipra_ring)
          (add_le_add_right (D*(U+V)*(U*V)) (mul_le_mul_right (U*V*V)
            (le_trans degree.andE₂.andE₂ (le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N square))))))
        (GaussianNamedInverseRate.rate_at _ _ _ _ _ _ j q
          (GaussianGammaRightHalfPlane.original_right_half_plane_euler_rate z R B A N (.andI h.andE₂ h.andE₁.andE₂.andE₁)
            h.andE₁.andE₁ h.andE₁.andE₂.andE₂ (.andI degree.andE₁ degree.andE₂.andE₁)))))

theorem original_quadrature_gamma_error (t p q z R B A N M : PTm n)
    (h : Γ ⊢[PRAAx] source z R B A)
    (hN : Γ ⊢[PRAAx] le (minimumDegree t R A) N)
    (hM : Γ ⊢[PRAAx] le (minimumCells t z R B A N) M)
    (hp : Γ ⊢[PRAAx] le (minimumPrecision t z R B A N M) p) :
    Γ ⊢[PRAAx] distanceBounded (observation (slack t) p z R B A N M)
      (ap2 gammaF q (gammaData z R B A)) (unit t+unit q) (unit t*unit q) :=
  let j := slack t; let hU := unit_positive (Γ := Γ) j
  from_finite_euler_error t q z R B A N _ h hN
    (distance_radius_mono _ _ _ _ two (unit j) (positive_product _ _ hU hU) hU
      (le_of_eq_add (d := zero) (by ipra_ring))
      (GaussianBetaFiniteEulerComparison.original_quadrature_euler_error j p j z R B A N M
        (.andI h.andE₁ (.andI h.andE₂ (degree_budgets t R A N hN).andE₁)) hM hp))

theorem computed_quadrature_gamma_error (t q z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) :
    Γ ⊢[PRAAx]
    let N := minimumDegree t R A
    let M := minimumCells t z R B A N
    let p := minimumPrecision t z R B A N M
    distanceBounded (observation (slack t) p z R B A N M) (ap2 gammaF q (gammaData z R B A))
      (unit t+unit q) (unit t*unit q) :=
  original_quadrature_gamma_error _ _ _ _ _ _ _ _ _ h (le_refl _) (le_refl _) (le_refl _)

theorem original_refinable_finite_beta_quadrature_Gamma_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    ((source (var 3) (var 4) (var 5) (var 6) ⋏
      le (minimumDegree (var 0) (var 4) (var 6)) (var 7) ⋏
      le (minimumCells (var 0) (var 3) (var 4) (var 5) (var 6) (var 7)) (var 8) ⋏
      le (minimumPrecision (var 0) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)) (var 1)) ⟶
      distanceBounded (observation (slack (var 0)) (var 1) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
        (ap2 gammaF (var 2) (gammaData (var 3) (var 4) (var 5) (var 6)))
        (unit (var 0)+unit (var 2)) (unit (var 0)*unit (var 2))) :=
  closeUniv 9 (.impI (original_quadrature_gamma_error _ _ _ _ _ _ _ _ _
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂))

theorem original_computed_finite_beta_quadrature_Gamma_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (source (var 2) (var 3) (var 4) (var 5) ⟶
      let N := minimumDegree (var 0) (var 3) (var 5)
      let M := minimumCells (var 0) (var 2) (var 3) (var 4) (var 5) N
      let p := minimumPrecision (var 0) (var 2) (var 3) (var 4) (var 5) N M
      distanceBounded (observation (slack (var 0)) p (var 2) (var 3) (var 4) (var 5) N M)
        (ap2 gammaF (var 1) (gammaData (var 2) (var 3) (var 4) (var 5)))
        (unit (var 0)+unit (var 1)) (unit (var 0)*unit (var 1))) :=
  closeUniv 6 (.impI (computed_quadrature_gamma_error _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianBetaFiniteGammaComparison
