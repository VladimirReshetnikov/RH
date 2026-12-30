import IPRADerivations.Analysis.Gamma.FunctionalEquations.Multiplication.Normalization.GaussianNamedRationalRoot
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfSqrtApart

/-! # The positive scale √(Nπ / √d) / D

The programs sample (√N / D) · (√π · d^(-1/4)). This factorization
gives both a lower bound and a square identity with the independent
quadrature for π. No root or lower bound is required as input. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedPiScale

open_ipra

open GaussianGammaCanonicalExponent (constantF)
open GaussianGaussMultiplicationHalfPower (halfData quarterCoefficient)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNamedProductRoot (root product)
open GaussianNamedProductApartness (height)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalNonnegativeProducts (nonnegative)
open GaussianRationalNonnegativeFractions (multiply_nonnegative_at fraction_nonnegative nonnegative_of_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "ratF" => GaussianNamedRationalRoot.nameF
local notation "sqrtPiF" => GaussianGammaHalfSqrtPi.nameF
local notation "piF" => GaussianGammaHalfPiName.nameF
local notation "quarterF" => GaussianNamedQuarterPower.nameF

def nameF := multiplyF ratF (multiplyF sqrtPiF quarterF)
def data (N D d : PTm n) := multiplyData ratF (multiplyF sqrtPiF quarterF)
  (GaussianNamedRationalRoot.data N D) (multiplyData sqrtPiF quarterF zero (GaussianNamedQuarterPower.data d))

def bound (N D d : PTm n) := height (GaussianNamedRationalRoot.height N D)
  (height GaussianGammaHalfSqrtApart.height (GaussianReciprocalRootBounds.height quarterCoefficient d))

def radicandF := multiplyF constantF (multiplyF piF GaussianGaussMultiplicationHalfPower.halfF)
def radicand (N D d : PTm n) := multiplyData constantF (multiplyF piF GaussianGaussMultiplicationHalfPower.halfF)
  (fraction N (D*D)) (multiplyData piF GaussianGaussMultiplicationHalfPower.halfF zero (halfData d))

theorem certified (N D d : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] root nameF radicandF (bound N D d) (data N D d) (radicand N D d) := by
  have hπ : Γ ⊢[PRAAx] root sqrtPiF piF GaussianGammaHalfSqrtApart.height zero zero :=
    .andI (GaussianGammaHalfSqrtValues.sqrt_regular _) (.andI (GaussianGammaHalfSqrtApart.apart _)
      (GaussianGammaHalfSqrtApart.square _ _))
  exact product (GaussianNamedRationalRoot.certified N D hN hD)
    (product hπ (GaussianReciprocalRootBounds.quarter d hd))

theorem sample (N D d p : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] nonnegative (ap2 nameF p (data N D d)) := by
  have hπ (s : PTm n) : Γ ⊢[PRAAx] nonnegative (ap2 sqrtPiF s zero) :=
    GaussianRationalNonnegativeProducts.congr (GaussianGammaHalfSqrtPi.sample_at s zero).eqSymm
      (fraction_nonnegative _ _ (GaussianCoefficientNameBounds.unit_positive _))
  exact multiply_nonnegative_at ratF (multiplyF sqrtPiF quarterF) _ _ p
    (GaussianNamedRationalRoot.sample N D _ hD)
    (multiply_nonnegative_at sqrtPiF quarterF _ _ _ (hπ _)
      (nonnegative_of_positive _ (GaussianNamedQuarterPower.sample_canonical d _)
        (GaussianNamedQuarterPower.sample_positive d _)))

theorem certified_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (le one (var 0) ⋏ le one (var 1) ⋏ le one (var 2) ⟶
      root nameF radicandF (bound (var 0) (var 1) (var 2))
        (data (var 0) (var 1) (var 2)) (radicand (var 0) (var 1) (var 2))) := by
  refine closeUniv 3 (.impI ?_)
  ipra_branch inputs
  ipra_rcases inputs as ⟨hN,hD,hd⟩
  exact certified _ _ _ hN hD hd

#print axioms certified
#print axioms sample
#print axioms certified_closed

end LeanProofs.IPRA.Analysis.GaussianNamedPiScale
