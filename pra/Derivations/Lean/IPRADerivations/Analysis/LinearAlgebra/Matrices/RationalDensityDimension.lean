import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Integral dimensions from a rational density

If a trace gives the dimension s as M times a/d and M consists
of b groups of d coordinates, the exact dimension is b times a. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalNaturalScaling

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal rationalEq_of_eq rationalEq_trans rationalEq_recode
  multiply_reciprocal_right multiply_one_right)
open RationalNaturalProducts (multiply_shuffle)
open RationalOrthogonalBasis (natCode_inj)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s M a d b : PTm n}

theorem dimension_of_density (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] M ≐ b*d)
    (h : Γ ⊢[PRAAx] rationalEq (natCode s)
      (multiply (natCode M) (multiply (natCode a) (reciprocal (natCode d))))) :
    Γ ⊢[PRAAx] s ≐ b*a := by
  have e := (natCode_congr hm).eqTrans (natCode_multiply b d).eqSymm
  apply natCode_inj
  refine rationalEq_trans h (rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode _))
  exact (multiply_congr e (.eqRefl _)).eqTrans ((multiply_shuffle _ _ _ _).eqTrans
    ((multiply_congr (natCode_multiply b a) (multiply_reciprocal_right _ (nat_nonzero d hd))).eqTrans
      (multiply_one_right _)))

#print axioms dimension_of_density

end LeanProofs.IPRA.Analysis.RationalNaturalScaling
