import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalFractions

/-! # An aggregate bound for squared errors

Taking the same precision (b + 1) Q in all b coordinates makes their
total squared error at most 1/Q, including when the list is empty. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalMetric

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalNaturalFractions (scale_fraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem squared_budget (b c e Q : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hq : Γ ⊢[PRAAx] le one Q) (fit : Γ ⊢[PRAAx] le (b*(c*c)*Q) (e*e)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode b) (squaredTolerance c e)) (fraction one Q) := by
  have he₂ := Common.one_le_mul _ _ he he
  refine rationalLE_congr (scale_fraction b (c*c) _ he₂) (.eqRefl _) ?_
  exact fraction_order _ _ _ _ he₂ hq (le_congr (mul_comm _ _) (one_mul _).eqSymm fit)

theorem unit_precision (b Q : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le one (succ b*Q) ⋏
      rationalLE (multiply (natCode b) (squaredTolerance one (succ b*Q))) (fraction one Q) := by
  have he := Common.one_le_mul _ _ (Common.one_le_succ b) hq
  refine .andI he (squared_budget _ _ _ _ he hq ?_)
  exact le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (mul_le_mul_right Q (le_succ_self b)) he)

#print axioms squared_budget
#print axioms unit_precision

end LeanProofs.IPRA.Analysis.GaussianRationalMetric
