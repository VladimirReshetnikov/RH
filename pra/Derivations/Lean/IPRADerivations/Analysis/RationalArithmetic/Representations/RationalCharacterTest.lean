import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentations

/-! # Separate rational arguments modulo integers with one rational multiplier

For a rational difference with signed numerator a, multiplication by
1 / (|a| + 1) gives absolute value less than one. If the resulting
difference is integral, the original arguments must agree. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalCharacterTest

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_mul zabs_ofNat zabs_congr)
open RationalArgmin (rationalEq)
open RationalAlgebra (multiply_add multiply_negative add_congr)
open RationalArithmetic (multiply negative)
open RationalDivision
open RationalGaussianEmbedding (scalarZero)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalRepresentations (represents_self represents_multiply)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b x : PTm n}

def testScale (x : PTm n) :=
  normalize (ZT.ofNat one) (succ (zabs (numeratorOf x)))

private theorem zero_of_large_factor (eq : Γ ⊢[PRAAx] a ≐ b*succ a) :
    Γ ⊢[PRAAx] a ≐ zero := by
  ipra_rcases lt_or_le zero b as pos | nil with [eq]
  · have big := le_congr (one_mul _) eq.eqSymm (mul_le_mul_right (succ a) pos)
    exact le_lt_absurd _ big (le_refl _)
  exact eq.eqTrans ((congrMul (le_antisymm nil (zero_le _)) (.eqRefl _)).eqTrans (zero_mul _))

theorem zero_of_integral_test
    (ok : Γ ⊢[PRAAx] denominatorOf (multiply (testScale x) x) ≐ one) :
    Γ ⊢[PRAAx] rationalEq x scalarZero := by
  let a := zabs (numeratorOf x)
  let y := multiply (testScale x) x
  have pos : Γ ⊢[PRAAx] le one (succ a) := Common.one_le_succ a
  have val := represents_multiply (testScale x) x _ _ _ _
    (normalize_preserves_value (ZT.ofNat one) (succ a) pos) (represents_self x)
  have abs := zabs_congr (ZT.toZ_eq val)
  have eq : Γ ⊢[PRAAx] a ≐ zabs (numeratorOf y)*denominatorOf x*succ a := by
    have left := zabs_mul (Γ := Γ) (ZT.ofNat one) (numeratorOf x)
    ipra_rw [zabs_mul (ZT.ofNat one * numeratorOf x) (ZT.ofNat (denominatorOf y)),
      zabs_mul (numeratorOf y) (ZT.ofNat (succ a*denominatorOf x)),left,zabs_ofNat one,
      zabs_ofNat (denominatorOf y),zabs_ofNat (succ a*denominatorOf x),ok] at abs
    exact Prf.eqTrans (by unfold a; ipra_ring) (abs.eqTrans (by ipra_ring))
  exact rationalEq_zero_of_zabs_eq_zero (zero_of_large_factor eq)

theorem equal_of_integral_test
    (ok : Γ ⊢[PRAAx] denominatorOf (multiply (testScale (subtract a b)) (subtract a b)) ≐ one) :
    Γ ⊢[PRAAx] rationalEq a b := by
  have eq := add_rationalEq_congr (zero_of_integral_test ok) (rationalEq_refl b)
  have same := (add_subtract_cancel a b).eqSymm.eqTrans (eq.eqTrans (add_zero_left b))
  exact rationalEq_trans (rationalEq_symm (rationalEq_recode _))
    (rationalEq_trans (rationalEq_of_eq same) (rationalEq_recode _))

theorem equal_of_scaled_difference
    (ok : let t := testScale (subtract a b)
          Γ ⊢[PRAAx] denominatorOf (subtract (multiply t a) (multiply t b)) ≐ one) :
    Γ ⊢[PRAAx] rationalEq a b := by
  let t := testScale (subtract a b)
  have eq := (multiply_add (Γ := Γ) t a (negative b)).eqTrans
    (add_congr (.eqRefl _) (multiply_negative t b))
  exact equal_of_integral_test ((congrSucc (congrSnd eq)).eqTrans ok)

#print axioms equal_of_scaled_difference
#print axioms zero_of_integral_test
#print axioms equal_of_integral_test

end LeanProofs.IPRA.Analysis.RationalCharacterTest
