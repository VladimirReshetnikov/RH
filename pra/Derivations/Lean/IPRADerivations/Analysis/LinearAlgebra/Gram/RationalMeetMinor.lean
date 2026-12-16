import IPRADerivations.Analysis.LinearAlgebra.Local.RationalExceptionalImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexDivisor

/-! # Lower bound for a full pairing minor

With as many rows as columns, the selector is square and integral.
In a factorization R = B C the determinant of B therefore divides
the determinant of the selected minor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalExceptionalImage

open_ipra
open GaussianRationalRowIndependence (transpose)
open PairedDiscriminants (magnitude)
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_refl
  rationalEq_multiply_congr)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalIntegralProjection (column_minor)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C R e q : PTm n}

theorem middle_factor {F Z : PTm n}
    (hf : Γ ⊢[PRAAx] integerRect F q q) (ib : Γ ⊢[PRAAx] integerMatrix B q)
    (ic : Γ ⊢[PRAAx] integerMatrix C q) (iz : Γ ⊢[PRAAx] integerMatrix Z q)
    (nz : Γ ⊢[PRAAx] nonzero (determinant Z q))
    (eq : Γ ⊢[PRAAx] matEq Z (matMul F (matMul B C q q q) q q q) q q) :
    Γ ⊢[PRAAx] dvd (magnitude (determinant B q)) (magnitude (determinant Z q)) ⋏
      le (magnitude (determinant B q)) (magnitude (determinant Z q)) := by
  refine RationalIndexDivisor.index (integer_mul hf ic) ib iz nz (rationalEq_symm ?_)
  have bc := rationalEq_trans (determinant_matMul (Γ := Γ) B C q)
    (rationalEq_of_eq (multiply_commutative _ _))
  refine rationalEq_trans (determinant_congr_matEq _ _ q eq) ?_
  refine rationalEq_trans (determinant_matMul F _ q) ?_
  refine rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) bc) ?_
  exact rationalEq_trans (rationalEq_of_eq (multiply_associative _ _ _).eqSymm)
    (rationalEq_multiply_congr (rationalEq_symm (determinant_matMul F C q)) (rationalEq_refl _))

theorem full_lower (h : Γ ⊢[PRAAx] certificate A R e q)
    (size : Γ ⊢[PRAAx] e ≐ q)
    (ib : Γ ⊢[PRAAx] integerMatrix B q) (ic : Γ ⊢[PRAAx] integerMatrix C q)
    (eq : Γ ⊢[PRAAx] matEq R (matMul B C q q q) q q) :
    Γ ⊢[PRAAx] le (magnitude (determinant B q)) (magnitude (determinant (minor A R e q) q)) := by
  let F := transpose (selector A e q) e q
  let Z := minor A R e q
  have hf : Γ ⊢[PRAAx] integerRect F q e := integer_transpose (column_minor h.andE₁).andE₁
  have square : Γ ⊢[PRAAx] matEq Z (matMul F R q e q) q q := matEq_refl Z q q
  ipra_rw [size] at square using [subst_matEq,subst_matMul]
  ipra_rw [size] at hf using [subst_integerRect]
  exact (middle_factor hf ib ic h.andE₂.andE₁ h.andE₂.andE₂.andE₁
    (matEq_trans square (matMul_congr_right F q q q eq))).andE₂

#print axioms full_lower

end LeanProofs.IPRA.Analysis.RationalExceptionalImage
