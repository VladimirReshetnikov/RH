import IPRADerivations.Analysis.Names.FiniteOperations.Products.Bounds.GaussianNamedMultiplyRate
import IPRADerivations.Analysis.Exponential.PositiveAxis.GaussianPositiveExponentialMajorant
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianRadiusExponentialName
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-!
# Exponential samples on a disk

For an input name bounded by `r`, every exponential sample is bounded
by `3^R` for any `R ≥ r`. The observation clock still uses `r`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianCyclicExponentialSamples

open_ipra
open GaussianRadiusExponentialName (input nameF data)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleBound (R : PTm n) : PTm n := pw (num 3) R
ipra_subst sampleBound

theorem exponential_bound (f : PR 2) (R x p : PTm n) (h : Γ ⊢[PRAAx] input f R x) :
    Γ ⊢[PRAAx] bounded (ap2 (nameF f) p (data R x)) (sampleBound R) one :=
  bound_congr (GaussianRadiusExponentialName.sample_at f R p x).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianPositiveExponentialMajorant.disk_bound _ _ _ (GaussianRadiusExponentialName.query_bound f R x p h))

theorem exponential_bound_of_le (f : PR 2) (r R x p : PTm n)
    (hf : Γ ⊢[PRAAx] input f r x) (hr : Γ ⊢[PRAAx] le r R) :
    Γ ⊢[PRAAx] bounded (ap2 (nameF f) p (data r x)) (sampleBound R) one :=
  GaussianCoefficientNameBounds.bounded_radius_mono_one
    (pw_le_pw_exp (Common.one_le_succ two) hr)
    (exponential_bound f r x p hf)

theorem exponential_samples_of_le (f : PR 2) (r R x : PTm n)
    (hf : Γ ⊢[PRAAx] input f r x) (hr : Γ ⊢[PRAAx] le r R) :
    Γ ⊢[PRAAx] GaussianNamedMultiplyRate.sampleBound (nameF f) (data r x) (sampleBound R) := by
  ipra_enter with [h' := hf, hr' := hr]
  let sh (t : PTm n) := Syn.shift t
  simpa only [GaussianNamedMultiplyRate.sampleBound,Syn.shift,sh,GaussianRadiusExponentialName.subst_data,
    subst_sampleBound] using exponential_bound_of_le f (sh r) (sh R) (sh x) (var 0) h' hr'

theorem exponential_samples (f : PR 2) (R x : PTm n) (hf : Γ ⊢[PRAAx] input f R x) :
    Γ ⊢[PRAAx] GaussianNamedMultiplyRate.sampleBound (nameF f) (data R x) (sampleBound R) :=
  exponential_samples_of_le f R R x hf (le_refl R)

#print axioms exponential_bound_of_le
#print axioms exponential_samples

end LeanProofs.IPRA.Analysis.GaussianCyclicExponentialSamples
