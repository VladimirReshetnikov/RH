import IPRADerivations.Analysis.Gamma.FunctionalEquations.Multiplication.Normalization.GaussianReciprocalRootBounds
import IPRADerivations.Analysis.Names.Apartness.GaussianNamedFractionApart
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GaussianRationalNonnegativeFractions

/-! # A nonzero name for √N / D

Use (N / D) times the reciprocal half-power of N. Squaring this
product cancels one copy of the numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedRationalRoot

open_ipra

open GaussianGammaCanonicalExponent (constantF constant_regular constant_at)
open GaussianGammaWeierstrassApproximant (constant_product_cross constant_data_cross)
open GaussianGaussMultiplicationHalfPower (halfData halfCoefficient)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (cross_trans)
open GaussianNamedProductRoot (root product change_target)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalNonnegativeProducts (nonnegative)
open GaussianRationalNonnegativeFractions (multiply_nonnegative_at fraction_nonnegative nonnegative_of_positive)
open GaussianRationalHorner (qmul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nameF := multiplyF constantF GaussianGaussMultiplicationHalfPower.halfF
def data (N D : PTm n) := multiplyData constantF GaussianGaussMultiplicationHalfPower.halfF (fraction N D) (halfData N)
def height (N D : PTm n) := GaussianNamedProductApartness.height
  (GaussianNamedFractionApart.height D) (GaussianReciprocalRootBounds.height halfCoefficient N)

theorem certified (N D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] root nameF constantF (height N D) (data N D) (fraction N (D*D)) := by
  let c := fraction N D
  have hc : Γ ⊢[PRAAx] root constantF constantF (GaussianNamedFractionApart.height D) c (qmul c c) :=
    .andI (constant_regular _) (.andI (GaussianNamedFractionApart.apart N D hN hD)
      (constant_product_cross c c))
  exact change_target (product hc (GaussianReciprocalRootBounds.half N hN))
    (cross_trans _ _ _ _ _ _ (constant_product_cross _ _)
      (constant_data_cross _ _ (GaussianNamedFractionApart.square_cancel N D hN hD)))

theorem sample (N D p : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] nonnegative (ap2 nameF p (data N D)) :=
  multiply_nonnegative_at constantF GaussianGaussMultiplicationHalfPower.halfF _ _ p
    (GaussianRationalNonnegativeProducts.congr (constant_at _ _).eqSymm (fraction_nonnegative N D hD))
    (nonnegative_of_positive _ (GaussianGaussMultiplicationHalfPower.half_sample_canonical _ _)
      (GaussianGaussMultiplicationHalfPower.half_sample_positive N _))

#print axioms certified
#print axioms sample

end LeanProofs.IPRA.Analysis.GaussianNamedRationalRoot
