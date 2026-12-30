import IPRADerivations.Analysis.Gamma.EulerProducts.Gauss.Cutoffs.GaussianGaussEulerFiniteApartness
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfSqrtValues
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedApartnessTransport

/-! # Apartness and square of the independent square-root name for π

The reciprocal construction of Γ(1/2) supplies an explicit lower bound.
Transport to the bounded-search sampler costs one extra binary digit.
The square of the sampler agrees with the original π quadrature. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianGammaHalfSqrtApart

open_ipra
open ComplexLogarithmRemainder (oneCode)
open GaussianGammaHalfSquareLimit (gammaHalf gamma_source gamma_regular original_half_square_is_pi)
open GaussianGammaHalfSqrtPi (nameF original_half_is_sqrt_pi)
open GaussianGammaHalfSqrtValues (sqrt_regular)
open GaussianGammaReciprocalInverse (gammaF original_gamma_inverse)
open GaussianGaussEulerFiniteApartness (inverseApartClock inverse_name_apart)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def height : PTm n :=
  succ (inverseApartClock GaussianGammaC7Name.nameF (GaussianGammaC7Name.data oneCode one two))

ipra_subst height [inverseApartClock, one, two]

theorem apart (x : PTm n) : Γ ⊢[PRAAx] GaussianNameReciprocal.apart nameF height x := by
  have hs := (original_gamma_inverse (Γ := Γ) oneCode one two one two gamma_source).andE₁
  exact GaussianNamedApartnessTransport.transport gammaF nameF _ gammaHalf x
    (inverse_name_apart _ _ _ hs) (original_half_is_sqrt_pi x)

theorem square (x y : PTm n) : Γ ⊢[PRAAx]
    crossEquivalent (multiplyF nameF nameF) GaussianGammaHalfPiName.nameF
      (multiplyData nameF nameF x x) y := by
  have eq := cross_symm _ _ _ _ (original_half_is_sqrt_pi (Γ := Γ) x)
  have hx := sqrt_regular (Γ := Γ) x
  exact cross_trans _ _ _ _ _ _
    (GaussianGammaAdjacentCutoff.multiply_cross nameF gammaF nameF gammaF x gammaHalf x gammaHalf
      hx gamma_regular hx gamma_regular eq eq)
    (original_half_square_is_pi y)

#print axioms apart
#print axioms square

end LeanProofs.IPRA.Analysis.GaussianGammaHalfSqrtApart
