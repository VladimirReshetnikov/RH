import IPRADerivations.Analysis.Names.FiniteOperations.Products.Bounds.GaussianNamedMultiplyRate

/-!
# Uniform sample bounds for Gaussian names

A constant name returns its parameter at every precision. Any uniform
sample bound can be enlarged without changing the underlying name.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSampleBounds

open_ipra
open GaussianNamedMultiplyRate (sampleBound sample_bound_at)
open GaussianRationalMetric (bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem constant_samples (x M : PTm n) (h : Γ ⊢[PRAAx] bounded x M one) :
    Γ ⊢[PRAAx] sampleBound (PTm.toPR (var 1 : PTm 2)) x M := by
  ipra_enter with [hs := h] using [one]
  exact GaussianRationalReciprocal.bound_congr
    (GaussianNameRingLaws.constant_parameter_at (var 0) (Syn.shift x)).eqSymm (.eqRefl _) (.eqRefl _) hs

theorem widen_samples (f : PR 2) (x A C : PTm n) (hA : Γ ⊢[PRAAx] le A C)
    (h : Γ ⊢[PRAAx] sampleBound f x A) : Γ ⊢[PRAAx] sampleBound f x C := by
  ipra_enter with [hs := h, hAs := hA]
  exact GaussianCoefficientNameBounds.bounded_radius_mono_one hAs
    (sample_bound_at f (Syn.shift x) (Syn.shift A) (var 0) hs)

end LeanProofs.IPRA.Analysis.GaussianSampleBounds
