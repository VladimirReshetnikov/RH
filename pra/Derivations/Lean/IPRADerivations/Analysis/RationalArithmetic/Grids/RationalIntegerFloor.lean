import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCommonScale
import IPRADerivations.Foundations.SignedFloor

/-! # The integral floor of a signed rational code

Signed Euclidean division represents the error by a nonnegative remainder
over the original denominator. This works for unreduced codes as well. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalIntegerFloor

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor subst_zfloor zrem zfloor_div_mod)
open GaussianRationalMetric (comparison_of_cleared)
open RationalArgmin (rationalLE denominator_positive)
open RationalArithmetic (multiply represents)
open RationalCommonScale (product_represents)
open RationalDivision (subtract)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value
  normalize_unit_denominator)
open RationalRepresentations (represents_self represents_add represents_negative scalar_congr)
open RationalSignedInteger (natCode_represents)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def floor (x : PTm n) := normalize (zfloor (numeratorOf x) (denominatorOf x)) one

ipra_subst floor [subst_normalize,subst_zfloor,subst_numeratorOf,subst_denominatorOf]

theorem integral (x : PTm n) : Γ ⊢[PRAAx] denominatorOf (floor x) ≐ one :=
  normalize_unit_denominator _

theorem residual (x : PTm n) :
    let D := denominatorOf x
    let r := zrem (numeratorOf x) D
    Γ ⊢[PRAAx] represents (subtract x (floor x)) (ZT.ofNat r) D ⋏ lt r D := by
  intro D r
  have dm := zfloor_div_mod (numeratorOf x) D (denominator_positive (Γ := Γ) x)
  have val : Γ ⊢[PRAAx] represents (floor x) (zfloor (numeratorOf x) D) one :=
    normalize_preserves_value _ _ (le_refl one)
  refine .andI (scalar_congr (.eqRefl _) ?_ (Common.mul_one_right D)
    (represents_add _ _ _ _ _ _ (represents_self x) (represents_negative _ _ _ val))) dm.andE₂
  ipra_lc [D,r] ZT.toZ_eq dm.andE₁

theorem square_bound (x : PTm n) :
    Γ ⊢[PRAAx] rationalLE (multiply (subtract x (floor x)) (subtract x (floor x))) scalarOne := by
  have h := residual (Γ := Γ) x
  have hd := denominator_positive (Γ := Γ) x
  have low := le_of_lt h.andE₂
  exact comparison_of_cleared _ _ _ _ _ _ (Common.one_le_mul _ _ hd hd) (le_refl one)
    (product_represents h.andE₁ h.andE₁) (natCode_represents one)
    (mul_le_mul_left one (Common.mul_le_mul low low))

#print axioms subst_floor
#print axioms integral
#print axioms residual
#print axioms square_bound

end LeanProofs.IPRA.Analysis.RationalIntegerFloor
