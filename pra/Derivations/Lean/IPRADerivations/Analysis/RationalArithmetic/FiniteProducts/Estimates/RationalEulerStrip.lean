import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalPowerComplement

/-! # Removing one complementary Euler factor

For q = 1+d, a bound (1−1/q)s ≤ t gives (W/D)s ≤ (Wq/Dd)t.
Only the multiplier must be nonnegative. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalFiniteProduct

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open RationalAlgebra (positive_product multiply_associative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_guard multiply_monotone)
open RationalDivision (subtract)
open RationalGaussianEmbedding (scalarOne)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem strip_step {D d q s t : PTm n} (W : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] le one d)
    (split : Γ ⊢[PRAAx] q ≐ one+d)
    (step : Γ ⊢[PRAAx] rationalLE (multiply (subtract scalarOne (fraction one q)) s) t) :
    Γ ⊢[PRAAx] rationalLE (multiply (fraction W D) s) (multiply (fraction (W*q) (D*d)) t) := by
  let A := fraction (W*q) (D*d)
  let B := subtract scalarOne (fraction one q)
  have h := positive_product hD hd
  have hq := le_congr (.eqRefl _) split.eqSymm (le_add_right one d)
  have cancel : Γ ⊢[PRAAx] multiply A B ≐ fraction W D := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
      (RationalNormalForm.normalize_well_formed _ _ hD)
      (RationalRepresentations.represents_multiply _ _ _ _ _ _
        (fraction_represents (W*q) (D*d) h)
        (RationalPowerComplement.complement (fraction_represents one q hq) split))
      (fraction_represents W D hD) (positive_product h hq) hD
    ipra_lc
  have nonneg := fraction_order zero one (W*q) (D*d) (le_refl _) h
    (le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _))
  exact rationalLE_congr
    ((multiply_associative A B s).eqSymm.eqTrans (multiply_congr cancel (.eqRefl _)))
    (.eqRefl _) (multiply_monotone A _ _ (nonneg_num_of_rationalLE_zero nonneg) step)

#print axioms strip_step

end LeanProofs.IPRA.Analysis.RationalFiniteProduct
