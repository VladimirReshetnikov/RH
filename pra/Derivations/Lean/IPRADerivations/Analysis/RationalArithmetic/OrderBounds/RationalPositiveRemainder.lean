import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws
import IPRADerivations.Core.InductTactics

/-! # A strict deficit forces a positive remainder

The comparisons are between represented rational values, so these
implications do not require any of the codes to be normalized. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalOrderLaws

open_ipra
open RationalArgmin (rationalLE denominator_positive reflexive transitive)
open RationalArithmetic (add multiply)
open RationalDivision (positive rationalEq_add_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalOppositeSignProduct (nonpositive_of_representation)
open RationalRepresentations (represents_self)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem positive_or_nonpositive (Z : PTm n) :
    Γ ⊢[PRAAx] positive Z ⋎ rationalLE Z scalarZero :=
  .orE (lt_or_le (numeratorOf Z).neg (numeratorOf Z).pos) (.orI₁ .hyp0)
    (.orI₂ (nonpositive_of_representation _ _ _ (denominator_positive Z) (represents_self Z) .hyp0))

theorem positive_of_gap {X Y Z : PTm n} (h : Γ ⊢[PRAAx] rationalLE X (add Y Z))
    (gap : Γ ⊢[PRAAx] neg (rationalLE X Y)) : Γ ⊢[PRAAx] positive Z := by
  ipra_cases (positive_or_nonpositive Z) as [hp,hz] with [h,gap]
  · exact hp
  have back := rationalLE_of_rationalEq_right (rationalEq_add_zero_right Y)
    (rationalLE_add_nonneg (reflexive Y) hz)
  exact .botE _ (gap.impE (transitive h back))

/-- Multiplication by a positive rational preserves a strict deficit. -/
theorem positive_remainder {r C M Z : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (multiply r C) (add (multiply r M) Z))
    (gap : Γ ⊢[PRAAx] neg (rationalLE C M)) (hr : Γ ⊢[PRAAx] positive r) :
    Γ ⊢[PRAAx] positive Z :=
  positive_of_gap h (.impI (gap.wk.impE (cancel_positive_rationalLE hr.wk .hyp0)))

#print axioms positive_or_nonpositive
#print axioms positive_of_gap
#print axioms positive_remainder

end LeanProofs.IPRA.Analysis.RationalOrderLaws
