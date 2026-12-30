import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedEnergy
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Bounds.GaussianBoundedConstantProductName
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound

/-! # Scaling the energy by a positive natural denominator

The sampler multiplies the finite sum by 1/D at a uniform clock.
The value agrees with ordinary multiplication of names and every
observation is a nonnegative rational. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedEnergy

open_ipra

open GaussianBoundedConstantProductName (clock name_regular ordinary_product_identity)
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open GaussianConstantName (constantF)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNamedFiniteProductFamily (regularRows)
open GaussianNamedFiniteSumFamily (data)
open GaussianNamedPositiveExponentialOrder (positiveSamples)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply)
open GaussianRationalHorner (qmul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledF (f : PR 2) (t : PTm 2) :=
  GaussianBoundedConstantProductName.nameF (nameF f t)

def scaledData (D N x : PTm n) :=
  GaussianBoundedConstantProductName.data one (radiusPoint one D) (data N x)

ipra_subst scaledData

theorem scaled_at (f : PR 2) (t : PTm 2) (p D N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (scaledF f t) p (scaledData D N x) ≐
      qmul (radiusPoint one D) (ap2 (nameF f t) (clock p one) (data N x)) :=
  GaussianBoundedConstantProductName.sample_at _ _ _ _ _

theorem scaled_input (f : PR 2) (t : PTm 2) (D N x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] regularRows f t N x) :
    Γ ⊢[PRAAx] GaussianBoundedConstantProductName.input (nameF f t)
      one (radiusPoint one D) (data N x) :=
  .andI (regular f t N x h)
    (bounded_radius_mono_den (le_refl one) hd (radius_bounded _ _ hd))

theorem scaled_regular (f : PR 2) (t : PTm 2) (D N x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] regularRows f t N x) :
    Γ ⊢[PRAAx] pointCN (scaledF f t) (scaledData D N x) :=
  name_regular _ _ _ _ (scaled_input _ _ _ _ _ hd h)

theorem scaled_value (f : PR 2) (t : PTm 2) (D N x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] regularRows f t N x) :
    Γ ⊢[PRAAx] crossEquivalent (scaledF f t) (multiplyF constantF (nameF f t))
      (scaledData D N x) (multiplyData constantF (nameF f t) (radiusPoint one D) (data N x)) :=
  ordinary_product_identity _ _ _ _ (scaled_input _ _ _ _ _ hd h)

theorem scaled_positive (f : PR 2) (t : PTm 2) (p D N x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] positive (ap2 (scaledF f t) p (scaledData D N x)) :=
  positive_congr (scaled_at f t p D N x).eqSymm
    (positive_multiply _ _ (actual_positive_fraction one D hd) (sample_positive _ _ _ _ _))

theorem scaled_nonnegative (f : PR 2) (t : PTm 2) (D N x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] positiveSamples (scaledF f t) (scaledData D N x) := by
  ipra_enter with [hd] using [subst_scaledData]
  exact scaled_positive _ _ _ _ _ _ hd

#print axioms scaled_at
#print axioms scaled_input
#print axioms scaled_regular
#print axioms scaled_value
#print axioms scaled_positive
#print axioms scaled_nonnegative

end LeanProofs.IPRA.Analysis.GaussianNamedEnergy
