import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding

/-! # Clearing an upper bound along the order on nonnegative rational codes

Neither code needs to be reduced. Only stored denominators are cancelled,
so the external multipliers may be zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalOrderCeiling

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianPositiveRealArithmetic (sign numerator natural_representation)
open GaussianRationalL1 (nonnegative_of_representation nonnegative_of_lower)
open GaussianRationalMetric (comparison_to_cleared)
open RationalArgmin (rationalLE denominator_positive)
open RationalGaussianEmbedding (scalarZero scalar_zero_represents)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem abs_numerator_of_sign (q : PTm n) (hq : Γ ⊢[PRAAx] sign q) :
    Γ ⊢[PRAAx] zabs (numeratorOf q) ≐ numerator q := by
  have e : Γ ⊢[PRAAx] monus (numeratorOf q).neg (numeratorOf q).pos ≐ zero := hq
  exact (congrAdd (.eqRefl _) e).eqTrans (add_zero _)

/-- A bound on the absolute numerator of an upper estimate also holds
for any smaller nonnegative rational, with its own denominator. -/
theorem cross_of_order (q u bot top : PTm n)
    (lower : Γ ⊢[PRAAx] rationalLE scalarZero q)
    (upper : Γ ⊢[PRAAx] rationalLE q u)
    (test : Γ ⊢[PRAAx] le (zabs (numeratorOf u)*bot) (top*denominatorOf u)) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf q)*bot) (top*denominatorOf q) := by
  have hz : Γ ⊢[PRAAx] sign (scalarZero : PTm n) :=
    nonnegative_of_representation _ zero one (le_refl one) (scalar_zero_represents one)
  have hq := nonnegative_of_lower _ _ hz lower
  have hu := nonnegative_of_lower _ _ hq upper
  have cmp := comparison_to_cleared q u _ _ _ _
    (natural_representation q hq) (natural_representation u hu) upper
  have lhs := Common.mul_le_mul cmp (le_refl bot)
  have rhs := Common.mul_le_mul
    (le_congr (congrMul (abs_numerator_of_sign u hu) (.eqRefl _)) (.eqRefl _) test)
    (le_refl (denominatorOf q))
  refine le_congr (congrMul (abs_numerator_of_sign q hq).eqSymm (.eqRefl _)) (.eqRefl _)
    (Common.mul_cancel_le (denominator_positive u) ?_)
  refine le_trans (b := numerator u*bot*denominatorOf q) ?_ ?_
  · exact le_congr (by ipra_ring) (by ipra_ring) lhs
  · exact le_congr (.eqRefl _) (by ipra_ring) rhs

#print axioms abs_numerator_of_sign
#print axioms cross_of_order

end LeanProofs.IPRA.Analysis.RationalOrderCeiling
