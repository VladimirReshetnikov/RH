import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadial
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerProductCut

/-! # Accuracy of the scalar in the radial filling matrix

The degree cutoff enforces the operator bound. An independent cutoff
controls the finite reciprocal. Taking their maximum gives both
properties for the same coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 18200

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT subst_maxT le_maxT_l le_maxT_r)
open GaussianCoefficientNameBounds (unit)
open GaussianEulerIntegrandName (decayF decayData)
open GaussianFiniteExponentialReciprocal (cutoff subst_cutoff)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedInverseRate (independentRate)
open GaussianRadialSplit (scale scale_positive decay_product subst_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q : PTm n}

def radialDegree (D d L S p : PTm n) :=
  maxT (heightSum D d) (cutoff (L*S) (succ (succ p)))

def radialScalar (D d L S Q p : PTm n) :=
  damping (radialTop L S Q p) (radialDen p) (L*S) (scale L * Q) (radialDegree D d L S p)

ipra_subst radialDegree
ipra_subst radialScalar

theorem degree_le_radialDegree (D d L S p : PTm n) :
    Γ ⊢[PRAAx] le (heightSum D d) (radialDegree D d L S p) :=
  le_maxT_l _ _

theorem radialScalar_rate (D d L S p : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] independentRate constantF decayF (radialScalar D d L S Q p)
      (decayData S (two*Q)) one (unit p) := by
  have h := Common.one_le_mul _ _ (scale_positive L) hq
  exact GaussianEulerProductCut.dyadic (L*S) (scale L*Q) S (scale L*Q)
    (radialDegree D d L S p) p h h (le_maxT_r _ _) (decay_product L S Q hq)

#print axioms subst_radialDegree
#print axioms subst_radialScalar
#print axioms degree_le_radialDegree
#print axioms radialScalar_rate

end LeanProofs.IPRA.Analysis.GaussianFillingAction
