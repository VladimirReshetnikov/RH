import IPRADerivations.Analysis.Gamma.FunctionalEquations.ReciprocalGamma.GaussianGammaAdjacentCutoff
import IPRADerivations.Analysis.Gamma.HalfInteger.EulerProducts.GaussianGammaHalfSquareLimit
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfSqrtValues

/-! # Squaring the named positive square root of π

Both factors agree with Γ(1/2). The square limit for Γ(1/2) then
identifies their product with the native π name. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGammaHalfSqrtPiSquare

open_ipra
open GaussianCoefficientNameBounds (unit)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaHalfSqrtPi (original_half_is_sqrt_pi)
open GaussianGammaHalfSqrtValues (sqrtF sqrt_regular)
open GaussianGammaHalfSquareLimit (gamma_regular original_half_square_is_pi)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans cross_diagonal_at)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareF : PR 2 := multiplyF sqrtF sqrtF

def data (x : PTm n) := multiplyData sqrtF sqrtF x x

ipra_subst data [GaussianNameArithmetic.subst_multiplyData]

theorem square_cross (x : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent squareF GaussianGammaHalfPiName.nameF (data x) x := by
  have root := cross_symm _ _ _ _ (original_half_is_sqrt_pi (Γ := Γ) x)
  have reg := sqrt_regular (Γ := Γ) x
  exact cross_trans _ _ _ _ _ _
    (multiply_cross _ _ _ _ _ _ _ _ reg gamma_regular reg gamma_regular root root)
    (original_half_square_is_pi x)

theorem square_at (p x : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (ap2 squareF p (data x)) (ap2 GaussianGammaHalfPiName.nameF p x)
      two (unit p) :=
  cross_diagonal_at p (square_cross x)

#print axioms subst_data
#print axioms square_cross
#print axioms square_at

end LeanProofs.IPRA.Analysis.GaussianGammaHalfSqrtPiSquare
