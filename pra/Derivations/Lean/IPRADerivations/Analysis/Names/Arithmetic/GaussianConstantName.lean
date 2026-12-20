import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameRingLaws

/-!
# Constant Gaussian names

The program returns the supplied point at every precision. The common
sample gives the two-precision bound and hence regularity.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianConstantName

open_ipra
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constantF : PR 2 := PTm.toPR (var 1 : PTm 2)

theorem constant_at (p q : PTm n) : Γ ⊢[PRAAx] ap2 constantF p q ≐ q :=
  GaussianNameRingLaws.constant_parameter_at p q

theorem constant_regularity (q s t : PTm n) : Γ ⊢[PRAAx]
    distanceBounded (ap2 constantF s q) (ap2 constantF t q) (unit s+unit t) (unit s*unit t) :=
  GaussianNameRingLaws.constant_parameter_regularity q s t

theorem constant_regular (q : PTm n) : Γ ⊢[PRAAx] pointCN constantF q :=
  GaussianNameRingLaws.constant_parameter_regular q

end LeanProofs.IPRA.Analysis.GaussianConstantName

-- Existing callers use these names throughout the analysis library.
namespace LeanProofs.IPRA.Analysis.GaussianGammaCanonicalExponent
export GaussianConstantName (constantF constant_at constant_regularity constant_regular)
end LeanProofs.IPRA.Analysis.GaussianGammaCanonicalExponent
