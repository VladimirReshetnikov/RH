import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # Positivity from a scaled sum

A positive scalar can be cancelled when its product is a sum of
positive rationals. All input codes may be unnormalized. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalOrderLaws

open_ipra
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply)
open RationalDivision (positive rationalEq_refl)
open RationalGaussianEmbedding (scalarZero)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c X Y Z : PTm n}

theorem positive_add_of_nonneg (hy : Γ ⊢[PRAAx] positive Y)
    (hz : Γ ⊢[PRAAx] rationalLE scalarZero Z) :
    Γ ⊢[PRAAx] positive (add Y Z) :=
  positive_of_le_pos hy (rationalLE_of_add_nonneg hz (rationalEq_refl _))

theorem positive_of_mul_eq_add (h : Γ ⊢[PRAAx] multiply c X ≐ add Y Z)
    (hc : Γ ⊢[PRAAx] positive c) (hy : Γ ⊢[PRAAx] positive Y) (hz : Γ ⊢[PRAAx] positive Z) :
    Γ ⊢[PRAAx] positive X :=
  positive_right_of_mul_pos
    (positive_congr h.eqSymm (positive_add_of_nonneg hy (positive_nonneg hz))) hc

theorem positive_four : Γ ⊢[PRAAx] positive (natCode (num 4) : PTm n) :=
  positive_natCode_of_pos (Common.one_le_succ (num 3))

theorem positive_of_four_eq_add (h : Γ ⊢[PRAAx] multiply (natCode (num 4)) X ≐ add Y Z)
    (hy : Γ ⊢[PRAAx] positive Y) (hz : Γ ⊢[PRAAx] positive Z) :
    Γ ⊢[PRAAx] positive X :=
  positive_of_mul_eq_add h positive_four hy hz

#print axioms positive_add_of_nonneg
#print axioms positive_of_mul_eq_add
#print axioms positive_four
#print axioms positive_of_four_eq_add

end LeanProofs.IPRA.Analysis.RationalOrderLaws
