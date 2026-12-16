import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticIntegralGap

/-! # Natural squared lengths of integral lattice vectors -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArgmin (rationalLE rationalEq denominator_positive)
open RationalArithmetic (order_of_representations)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_at integer_mul)
open RationalPositiveDefiniteInverse (quadForm quadForm_nonneg subst_quadForm)
open RationalRepresentations (represents_self)
open RationalSupMetric (numeratorOf subst_numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X m : PTm n}

def squaredLength (G X m : PTm n) :=
  let a := numeratorOf (quadForm G X m)
  monus a.pos a.neg

ipra_subst squaredLength [subst_numeratorOf,subst_quadForm]

theorem nonnegative_integer {c : PTm n}
    (nn : Γ ⊢[PRAAx] rationalLE (natCode zero) c) (den : Γ ⊢[PRAAx] denominatorOf c ≐ one) :
    let a := numeratorOf c
    Γ ⊢[PRAAx] rationalEq c (natCode (monus a.pos a.neg)) := by
  intro a
  let z := numeratorOf (natCode (zero : PTm n))
  let d := denominatorOf (natCode (zero : PTm n))
  have rep : Γ ⊢[PRAAx] zero*d+zero*zero+(z.pos*zero+z.neg*one) ≐
      z.pos*one+z.neg*zero+(zero*zero+zero*d) := natCode_represents zero
  have pos : Γ ⊢[PRAAx] le a.neg a.pos := by
    apply Common.mul_cancel_le (denominator_positive (natCode zero))
    change Γ ⊢[PRAAx] le (z.pos * denominatorOf c + a.neg*d) (a.pos*d + z.neg * denominatorOf c) at nn
    ipra_le! with [nn,den,rep]
  have split := eq_add_of_le pos
  let t := monus a.pos a.neg
  refine RationalArgmin.antisymm
    (order_of_representations _ _ _ _ _ _ (represents_self c) (natCode_represents t)
      (denominator_positive c) (le_refl one) ?_)
    (order_of_representations _ _ _ _ _ _ (natCode_represents t) (represents_self c)
      (le_refl one) (denominator_positive c) ?_)
  · change Γ ⊢[PRAAx] le (a.pos*one+a.neg*zero+(t*zero+zero*denominatorOf c))
      (t*denominatorOf c+zero*zero+(a.pos*zero+a.neg*one))
    ipra_le! with [den,split]
  change Γ ⊢[PRAAx] le (t*denominatorOf c+zero*zero+(a.pos*zero+a.neg*one))
    (a.pos*one+a.neg*zero+(t*zero+zero*denominatorOf c))
  ipra_le! with [den,split]

theorem squaredLength_eq (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (ix : Γ ⊢[PRAAx] integerRect X m one) :
    Γ ⊢[PRAAx] rationalEq (quadForm G X m) (natCode (squaredLength G X m)) := by
  have gram := integer_mul (integer_mul (integer_transpose ix) ig) ix
  exact nonnegative_integer (quadForm_nonneg G X m sg pg) (integer_at gram (le_refl one) (le_refl one))

#print axioms nonnegative_integer
#print axioms squaredLength_eq

end LeanProofs.IPRA.Analysis.RationalLatticeBox
