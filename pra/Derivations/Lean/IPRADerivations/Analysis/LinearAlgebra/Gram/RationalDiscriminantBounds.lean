import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalSplitFractions
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct
import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeFactors

/-! # Cleared discriminant bounds using the computed rational fractions

Read off numerators and denominators without testing signs. The
absolute value bounds the complementary Gram determinant itself,
and the product formula needs no separate positivity argument. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open GaussianRationalL1 (scalarAbs)
open RationalAbsoluteProduct (abs_split le_abs)
open RationalArgmin (rationalEq rationalLE denominator_positive)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_refl)
open RationalSupMetric (numeratorOf denominatorOf)

variable {a : ℕ} {Γ : List (Fm PTm a)}
variable {D G T z I τ C U A Z d x den M j f : PTm a}

def magnitude (c : PTm a) := zabs (numeratorOf c)
ipra_subst magnitude [subst_zabs,numeratorOf]

theorem bounds_of_product
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] le one den)
    (product : Γ ⊢[PRAAx] rationalEq Z (multiply (multiply C U) A))
    (common : Γ ⊢[PRAAx] le (D*denominatorOf C) (pw I two*magnitude C))
    (minor : Γ ⊢[PRAAx] le (pw (z*d) two*denominatorOf U) (magnitude U*pw x two))
    (full : Γ ⊢[PRAAx] le (pw (τ*den) two*magnitude Z)
      (pw (pw M (two*j*f)*d) two*denominatorOf Z))
    (scale : Γ ⊢[PRAAx] G*pw den two ≐ pw (pw M (two*j*f)*x*T) two) :
    Γ ⊢[PRAAx] splitBound D G T z I τ (magnitude A) (denominatorOf A) ⋏
      rationalLE A (scalarAbs A) := by
  have prod := RationalSplitFractions.split_le (denominator_positive C)
    (denominator_positive U) (denominator_positive A) (denominator_positive Z)
    (abs_split product) (RationalDivision.rationalEq_refl (scalarAbs C))
    (rationalEq_refl (scalarAbs U)) (rationalEq_refl (scalarAbs A))
    (RationalArgmin.eq_le (rationalEq_refl (scalarAbs Z)))
  have factors := three_factors (denominator_positive C) (denominator_positive U)
    common minor prod
  exact .andI (split_of_factors hd hi (denominator_positive Z) (denominator_positive A)
    factors full scale) (le_abs A)

#print axioms bounds_of_product

end LeanProofs.IPRA.Analysis.PairedDiscriminants
