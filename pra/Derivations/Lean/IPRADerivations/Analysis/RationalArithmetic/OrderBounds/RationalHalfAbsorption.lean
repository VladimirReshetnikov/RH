import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTraceBounds

/-! # Removing an additive error of at most one half -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalOrderLaws

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalAlgebra (add_commutative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add add_guard multiply)
open RationalDivision (add_rationalEq_congr rationalEq_multiply_one_left)
open RationalEnergyComparison (cancel_add)
open RationalGaussianEmbedding (scalarOne)
open RationalNaturalProducts (multiply_split_nat)
open RationalSignedInteger (natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M E : PTm n}

theorem half_add_half :
    Γ ⊢[PRAAx] add (fraction one two) (fraction one two) ≐ (scalarOne : PTm n) := by
  have h := fraction_represents (Γ := Γ) (one : PTm n) two Common.one_le_two
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (add_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (RationalRepresentations.represents_add _ _ _ _ _ _ h h)
    (fraction_represents one one (le_refl one))
    (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two) (le_refl one)
  ipra_lc

theorem half_le_of_add (h : Γ ⊢[PRAAx] rationalLE scalarOne (add M E))
    (he : Γ ⊢[PRAAx] rationalLE E (fraction one two)) :
    Γ ⊢[PRAAx] rationalLE (fraction one two) M :=
  cancel_add (z := fraction one two)
    (rationalLE_congr half_add_half.eqSymm (add_commutative M _)
      (transitive h (rationalLE_add_nonneg (reflexive M) he)))

theorem one_le_double_of_add (h : Γ ⊢[PRAAx] rationalLE scalarOne (add M E))
    (he : Γ ⊢[PRAAx] rationalLE E (fraction one two)) :
    Γ ⊢[PRAAx] rationalLE scalarOne (multiply (natCode two) M) := by
  have hm := half_le_of_add h he
  have t : Γ ⊢[PRAAx] (two : PTm n) ≐ one + one := by ipra_ring
  have unit := rationalEq_multiply_one_left (Γ := Γ) M
  have dbl := (multiply_congr (natCode_congr t) (.eqRefl M)).eqTrans
    ((multiply_split_nat M one one).eqTrans (add_rationalEq_congr unit unit))
  exact rationalLE_congr half_add_half dbl.eqSymm (rationalLE_add_nonneg hm hm)

#print axioms half_add_half
#print axioms half_le_of_add
#print axioms one_le_double_of_add

end LeanProofs.IPRA.Analysis.RationalOrderLaws
