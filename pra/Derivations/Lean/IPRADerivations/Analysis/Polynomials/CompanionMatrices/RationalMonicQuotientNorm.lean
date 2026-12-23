import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicDivisibility
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicRelativeNorm
import IPRADerivations.Analysis.RationalArithmetic.ProportionalProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder

/-! # Read the norm of the computed quotient

No local integrality is needed for the norm identity. The relative
norm test in degree one follows as soon as the numerator is live. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalMonicDivisibility

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq)
open RationalDivision (divide divide_of_product rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalFullRank (full_of_nonzero)
open RationalMonicBasisTest (relative relative_one)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_divide nonzero_of_rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A B m : PTm n}

theorem product_list_nonzero (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero)
    (a : Γ ⊢[PRAAx] nonzero (norm F A m)) (b : Γ ⊢[PRAAx] nonzero (norm F B m)) :
    Γ ⊢[PRAAx] nonzero
      (norm F (RationalScalarRows.rows (RationalMonicAction.productList F A B m) m) m) :=
  nonzero_of_rationalEq (RationalPrimeValuation.nonzero_multiply a b)
    (norm_of_equation hm hf (RationalScalarRows.shaped _ _) ha hb
      (RationalMonicAction.product_list F A B m hm len hf))

theorem quotient_norm (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero) (b : Γ ⊢[PRAAx] nonzero (norm F B m)) :
    Γ ⊢[PRAAx] rationalEq (norm F (quotient F A B m) m) (divide (norm F A m) (norm F B m)) := by
  have reg := full_of_nonzero (multiplicationMatrix F B m) m b
  have eq := RationalMonicAction.quotient_list F A B m hm len hf ha hb reg
  have h := norm_of_equation (Q := quotient F A B m) hm hf ha hb (RationalScalarRows.shaped _ _) eq
  exact rationalEq_symm (divide_of_product b
    (rationalEq_trans h (rationalEq_of_eq (multiply_commutative _ _))))

theorem relative_quotient (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero)
    (a : Γ ⊢[PRAAx] nonzero (norm F A m)) (b : Γ ⊢[PRAAx] nonzero (norm F B m)) :
    Γ ⊢[PRAAx] relative (norm F (quotient F A B m) m) (divide (norm F A m) (norm F B m)) one := by
  have eq := quotient_norm hm len hf ha hb b
  have nz := nonzero_divide a b
  exact .andI (nonzero_of_rationalEq nz eq) (rationalEq_trans eq (relative_one nz).andE₂)

#print axioms product_list_nonzero
#print axioms quotient_norm
#print axioms relative_quotient

end LeanProofs.IPRA.Analysis.RationalMonicDivisibility
