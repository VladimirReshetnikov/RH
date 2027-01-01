import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOperatorEnergy
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate

/-! # Exponential ceilings for squared operator bounds

A logarithmic bound on a positive rational gain suffices to replace it
by a computed exponential ceiling, including for negative exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalLogarithmRate (under top bottom fits paid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m k X Y J : PTm n} {b : ZT n}

theorem squaredGain_ceiling (hJ : Γ ⊢[PRAAx] le one J)
    (gain : Γ ⊢[PRAAx] squaredGain A m k (fraction X Y))
    (price : Γ ⊢[PRAAx] under X Y J b) :
    Γ ⊢[PRAAx] squaredGain A m k (fraction (top J b) (bottom J b)) :=
  squaredGain_mono gain (fraction_order _ _ _ _ price.andE₁.andE₂ (paid J b hJ).andE₁.andE₂
    (le_congr (mul_comm _ _) (.eqRefl _) (fits X Y J b hJ price)))

#print axioms squaredGain_ceiling

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
