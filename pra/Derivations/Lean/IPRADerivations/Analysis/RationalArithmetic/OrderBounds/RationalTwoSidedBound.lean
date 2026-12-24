import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTraceBounds
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Two-sided order bounds from a sum and a difference

All comparisons hold for arbitrary rational codes, including both
endpoints of the interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalOrderLaws

open_ipra
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add negative subst_negative)
open RationalDivision (subtract_self rationalEq_add_zero_right rationalEq_symm)
open RationalEnergyComparison (cancel_add)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M L : PTm n}

theorem negative_le_of_sum (hp : Γ ⊢[PRAAx] rationalLE scalarZero (add M L)) :
    Γ ⊢[PRAAx] rationalLE (negative M) L :=
  cancel_add (z := M) (rationalLE_congr (subtract_self M).eqSymm (.eqRefl _) hp)

theorem bounds_of_sums (hp : Γ ⊢[PRAAx] rationalLE scalarZero (add M L))
    (hm : Γ ⊢[PRAAx] rationalLE scalarZero (add M (negative L))) :
    Γ ⊢[PRAAx] rationalLE (negative M) L ⋏ rationalLE L M :=
  .andI (negative_le_of_sum hp) ((rationalLE_iff_zero_le_subtract L M).iffMpr hm)

theorem self_bounds (h : Γ ⊢[PRAAx] rationalLE scalarZero M) :
    Γ ⊢[PRAAx] rationalLE (negative M) M ⋏ rationalLE M M := by
  have h0 := rationalLE_of_rationalEq_right (rationalEq_symm (rationalEq_add_zero_right M)) h
  exact .andI (transitive (negative_le_of_sum h0) h) (reflexive M)

theorem negative_self_bounds (h : Γ ⊢[PRAAx] rationalLE scalarZero M) :
    Γ ⊢[PRAAx] rationalLE (negative M) (negative M) ⋏ rationalLE (negative M) M :=
  .andI (reflexive _) (self_bounds h).andE₁

theorem bounds_of_extreme (h : Γ ⊢[PRAAx] rationalLE scalarZero M)
    (edge : Γ ⊢[PRAAx] (L ≐ M) ⋎ (L ≐ negative M)) :
    Γ ⊢[PRAAx] rationalLE (negative M) L ⋏ rationalLE L M := by
  ipra_cases edge as [plus,minus] with [h]
  · ipra_rw* [plus] using [subst_rationalLE,subst_negative]
    exact self_bounds h
  · ipra_rw* [minus] using [subst_rationalLE,subst_negative]
    exact negative_self_bounds h

#print axioms negative_le_of_sum
#print axioms bounds_of_sums
#print axioms self_bounds
#print axioms negative_self_bounds
#print axioms bounds_of_extreme

end LeanProofs.IPRA.Analysis.RationalOrderLaws
