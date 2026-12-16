import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledUpper
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquaredBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Pair two squared budgets without square roots or division -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_multiply natCode_congr)
open RationalArithmetic (multiply multiply_monotone)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalNaturalProducts (multiply_shuffle)
open RationalDivision (multiply_one_left rationalEq_recode rationalEq_of_eq rationalEq_trans)
open RationalArgmin (rationalLE rationalLE_congr transitive eq_le)
open RationalGaussianEmbedding (scalarZero)
open RationalPositiveDefiniteInverse (rationalLE_mul_nonneg)
open RationalNonnegativeFiniteSums (product_nonnegative)
open private rationalLE_zero_of_nonneg_num from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
open RationalSquaredBounds (le_of_squares)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A common factor k in the two budgets cancels. No sign condition on the pairing X. -/
theorem paired_squares {X C D k d s : PTm n}
    (hk : Γ ⊢[PRAAx] le one k)
    (hc : Γ ⊢[PRAAx] rationalLE scalarZero C) (hd : Γ ⊢[PRAAx] rationalLE scalarZero D)
    (cs : Γ ⊢[PRAAx] rationalLE (multiply X X) (multiply C D))
    (small : Γ ⊢[PRAAx] rationalLE (multiply (natCode (k*(d*d))) C) (natCode one))
    (large : Γ ⊢[PRAAx] rationalLE D (natCode (k*(s*s)))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) X) (natCode s) := by
  let a := k*(d*d)
  let t := k*(s*s)
  have pair := rationalLE_mul_nonneg (product_nonnegative _ _ (rationalLE_zero_of_nonneg_num (natCode_nonnegative a)) hc) hd small large
  have eq (r : PTm n) : Γ ⊢[PRAAx] multiply (natCode k) (multiply (natCode r) (natCode r)) ≐
      natCode (k*(r*r)) :=
    (multiply_congr (.eqRefl _) (natCode_multiply _ _)).eqTrans (natCode_multiply _ _)
  have upper := eq_le (rationalEq_trans (rationalEq_of_eq (multiply_one_left (Γ := Γ) (natCode t)))
    (rationalEq_recode _))
  have mid := transitive (multiply_monotone _ _ _ (natCode_nonnegative a) cs)
    (rationalLE_congr (multiply_associative _ _ _) (.eqRefl _) (transitive pair upper))
  apply le_of_squares (rationalLE_zero_of_nonneg_num (natCode_nonnegative s))
  apply cancel_scale hk
  refine rationalLE_congr ?_ (eq s).eqSymm mid
  refine Prf.eqSymm ?_
  exact (multiply_congr (.eqRefl _) (multiply_shuffle _ _ _ _)).eqTrans
    ((multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr (eq d) (.eqRefl _)))

#print axioms paired_squares

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
