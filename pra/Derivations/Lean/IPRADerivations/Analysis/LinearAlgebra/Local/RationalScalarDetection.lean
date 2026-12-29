import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationVisibility
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

/-! # Detecting a field element from a single local scalar

For an integral field element Z, a normalized eigenrow reads a
scalar c with cL congruent to LZ. If c vanishes to one digit
beyond the cost of clearing the inverse of Z, then a nonzero Z
would force L itself to vanish modulo the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockAlgebraDeterminant (isRatField isRatField_zero_or_nonzero_inRegAlg)
open RationalBlockTriangular (zeroMat)
open RationalEntryExpansion (of_exponent)
open RationalLocalInversion (clearMatExp)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeSumFloor (atLeast subst_atLeast)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s e h Z E u L : PTm n}

theorem bound_one_by_one {A : PTm n} {t : ZT n}
    (small : Γ ⊢[PRAAx] atLeast p t (cell A zero zero)) :
    Γ ⊢[PRAAx] bound p A one one t := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [small] using [subst_atLeast,subst_cell]
  ipra_rw [Order.eq_zero_of_lt_one hi,Order.eq_zero_of_lt_one hj] using [subst_atLeast,subst_cell]
  exact small

theorem scalarEvaluation_zero (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (iz : Γ ⊢[PRAAx] integralRect p Z h h) (mem : Γ ⊢[PRAAx] inRegAlg E u h Z)
    (he : Γ ⊢[PRAAx] le (clearMatExp p (ratInv Z h) h h) e)
    (prec : Γ ⊢[PRAAx] le (e+one) s)
    (small : Γ ⊢[PRAAx] atLeast p (ZT.ofNat (e+one)) (scalarEvaluation h u L Z)) :
    Γ ⊢[PRAAx] matEq Z (zeroMat h h) h h := by
  unfold unitBasisEigenrow at row
  ipra_obtain ⟨iu,il,lu,eig⟩ := row
  have act := lowerAt prec (row_regular hp field.andE₁ iu il lu iz mem eig)
  unfold scalarEvaluation at small
  have low := integral_right hp (bound_one_by_one small) il
  have prod := transfer hp (of_equal hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) low) act
  have norm := lowerAt (le_trans (le_add_left one e) prec) lu
  ipra_cases (isRatField_zero_or_nonzero_inRegAlg field mem) as [z,nz] with [hp,he,prod,norm,iu]
  · exact z
  have vanish := recover_block_factor hp (of_exponent hp he) (ratInv_mul_right Z h nz) prod
  exact .botE _ ((identity_visible hp (le_refl one) (le_refl one)).impE
    (transfer hp (integral_right hp vanish iu) norm))

#print axioms bound_one_by_one
#print axioms scalarEvaluation_zero

end LeanProofs.IPRA.Analysis.RationalSplitColumn
