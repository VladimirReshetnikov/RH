import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-! A nonzero canonical Gaussian rational has modulus at least
the reciprocal of its own common denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalLowerBounds

open_ipra
open GaussianRationalHorner (canonical qzero)
open GaussianRationalL1 (rawDen raw_represents raw_den_positive)
open GaussianRationalFiniteRoots (norm_positive_of_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q : PTm n}

theorem lower_of_nonzero (hq : Γ ⊢[PRAAx] canonical q)
    (hn : Γ ⊢[PRAAx] neg (q ≐ qzero)) : Γ ⊢[PRAAx] lower q one (rawDen q) := by
  have d := raw_den_positive (Γ := Γ) q
  apply lower_from_representation _ _ _ _ _ d d (raw_represents q)
  exact le_congr (by ipra_ring) (.eqRefl _)
    (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono (le_refl (rawDen q * rawDen q))
      (norm_positive_of_nonzero q hq hn))

#print axioms lower_of_nonzero

end LeanProofs.IPRA.Analysis.GaussianRationalLowerBounds
