import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisHeight
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder

/-! # A norm cutoff separates the nonzero multiples of a column

If a natural bound T satisfies T^d ≤ C^d h(X), its size is controlled
by the height of every multiple XZ with Z nonzero and integral. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height subst_height)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (algMul)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalOrthogonalBasis (vecZero)
open RationalNonnegativePowerOrder (natural_power_order_reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X Y Z V C : PTm n}

theorem norm_le_product (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (nz : Γ ⊢[PRAAx] neg (vecZero Z d)) :
    Γ ⊢[PRAAx] le (norm E d X) (norm E d (algMul E d X Z)) :=
  le_congr (Common.mul_one_right _) (norm_product field.andE₁.andE₁ base ix iz)
    (mul_le_mul_left _ (norm_nonzero field nz))

theorem separated {T : PTm n} (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (hd : Γ ⊢[PRAAx] le one d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (nz : Γ ⊢[PRAAx] neg (vecZero Z d))
    (h : Γ ⊢[PRAAx] le (pw T d) (pw C d * norm E d X)) :
    Γ ⊢[PRAAx] le T (C * factor d D * height (algMul E d X Z) d) := by
  have bound := le_trans (norm_le_product field base ix iz nz)
    (norm_le_height field.andE₁ base cap (integer_product base ix iz))
  refine natural_power_order_reflect _ _ _ hd (le_congr (.eqRefl _)
    ?_ (le_trans h (mul_le_mul_left (pw C d) bound)))
  exact (mul_assoc _ _ _).eqSymm.eqTrans
    ((congrMul (pw_mul_bases _ _ d).eqSymm (.eqRefl _)).eqTrans (pw_mul_bases _ _ d).eqSymm)

#print axioms norm_le_product
#print axioms separated

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
