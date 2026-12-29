import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformError

/-! # Symmetry and weakening of uniform rational error bounds

The absolute difference is symmetric even for noncanonical codes.
Any exact rational equality gives the error bound at every positive
precision, and decreasing the requested precision preserves it. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra

open GaussianEuclideanDistanceName (fraction_order)
open GaussianRationalL1Algebra (qL1_negative)
open GaussianRationalSyntheticBounds (qL1_congr)
open GaussianRationalSyntheticDivision (reverse_difference)
open RationalAbsoluteProduct (abs_sub_le)
open RationalArgmin (rationalEq rationalLE_congr transitive)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm)
open RationalGaussianEmbedding (abs_embed embed embed_subtract)
open RationalOrderLaws (rationalLE_of_add_nonneg rationalLE_of_rationalEq_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y T D : PTm n}

theorem near.symm (h : Γ ⊢[PRAAx] near x y T) : Γ ⊢[PRAAx] near y x T := by
  have flip := (embed_subtract (Γ := Γ) y x).eqTrans (reverse_difference (embed x) (embed y))
  have norm := (qL1_congr flip).eqTrans
    ((qL1_negative _).eqTrans (qL1_congr (embed_subtract x y).eqSymm))
  exact rationalLE_of_rationalEq_left (abs_embed _) (rationalLE_congr norm.eqSymm (.eqRefl _)
    (rationalLE_of_rationalEq_left (rationalEq_symm (abs_embed _)) h))

theorem near.weaken (ht : Γ ⊢[PRAAx] le one T) (leq : Γ ⊢[PRAAx] le T D)
    (h : Γ ⊢[PRAAx] near x y D) : Γ ⊢[PRAAx] near x y T :=
  transitive h (fraction_order one D one T (le_trans ht leq) ht
    (le_congr (Common.mul_one_right T).eqSymm (one_mul D).eqSymm leq))

theorem near.of_rationalEq (ht : Γ ⊢[PRAAx] le one T) (e : Γ ⊢[PRAAx] rationalEq x y) :
    Γ ⊢[PRAAx] near x y T := by
  have pos := fraction_order zero one one T (le_refl one) ht
    (le_congr (mul_zero T).eqSymm (.eqRefl _) (zero_le _))
  have sx := rationalLE_of_add_nonneg (a := x) pos (rationalEq_refl _)
  have sy := rationalLE_of_add_nonneg (a := y) pos (rationalEq_refl _)
  exact abs_sub_le (rationalLE_of_rationalEq_left (rationalEq_symm e) sy)
    (rationalLE_of_rationalEq_left e sx)

theorem near.of_eq (ht : Γ ⊢[PRAAx] le one T) (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] near x y T :=
  near.of_rationalEq ht (rationalEq_of_eq e)

theorem near.transport {a b : PTm n} (ht : Γ ⊢[PRAAx] le one T)
    (left : Γ ⊢[PRAAx] near x a (two*(two*T)))
    (middle : Γ ⊢[PRAAx] near x y (two*(two*T)))
    (right : Γ ⊢[PRAAx] near y b (two*(two*T))) :
    Γ ⊢[PRAAx] near a b T := by
  have hu := Common.one_le_two_mul _ ht
  have cost := le_congr (Γ := Γ) (one_mul (two*T)) (.eqRefl _) (mul_le_mul_right (two*T) Common.one_le_two)
  exact near.join ht (near.symm (near.weaken hu cost left)) (near.join hu middle right)

#print axioms near.transport
#print axioms near.symm
#print axioms near.weaken
#print axioms near.of_rationalEq
#print axioms near.of_eq

end LeanProofs.IPRA.Analysis.RationalFiniteSum
