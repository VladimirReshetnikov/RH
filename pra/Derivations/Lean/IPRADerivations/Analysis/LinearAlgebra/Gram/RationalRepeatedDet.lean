import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalJacobiScalar

/-! # A repeated block gives a square determinant

If X commutes with I and acts by B on the columns J, it acts by B
also on I J. When the two families form a basis, the determinant of
X is the square of the determinant of B. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (hcatMat blockDiagMat determinant_blockDiag)
open RationalBlockTriangular (matEq_hcatMat)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq
  rationalEq_multiply_congr rationalEq_refl)
open RationalJacobiScalar (cancel_left)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X I J B h f : PTm n}

theorem repeated_det (dim : Γ ⊢[PRAAx] h ≐ f+f)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (hcatMat J (matMul I J h h f) h f f) h))
    (comm : Γ ⊢[PRAAx] matEq (matMul X I h h h) (matMul I X h h h) h h)
    (first : Γ ⊢[PRAAx] matEq (matMul X J h h f) (matMul J B h f f) h f) :
    Γ ⊢[PRAAx] rationalEq (determinant X h) (multiply (determinant B f) (determinant B f)) := by
  let K := matMul I J h h f
  let P := hcatMat J K h f f
  let D := blockDiagMat B B f f
  have second : Γ ⊢[PRAAx] matEq (matMul X K h h f) (matMul K B h f f) h f := by
    refine matEq_trans (matEq_symm (matMul_assoc X I J h h h f))
      (matEq_trans (matMul_congr_left J h h f comm) ?_)
    exact matEq_trans (matMul_assoc I X J h h h f)
      (matEq_trans (matMul_congr_right I h h f first) (matEq_symm (matMul_assoc I J B h h f f)))
  have basis : Γ ⊢[PRAAx] matEq (matMul X P h h (f+f)) (matMul P D h (f+f) (f+f)) h (f+f) :=
    matEq_trans (matMul_hcat_right X J K h h f f) (matEq_trans (matEq_hcatMat first second)
      (matEq_symm (matMul_hcat_blockDiag J K B B h f f)))
  ipra_rw [← dim] at basis using [subst_matEq,subst_matMul]
  have block := rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl D) dim))
    (determinant_blockDiag B B f f)
  apply cancel_left nz
  refine rationalEq_trans (rationalEq_of_eq (multiply_commutative _ _))
    (rationalEq_trans (rationalEq_symm (determinant_matMul X P h)) ?_)
  exact rationalEq_trans (determinant_congr_matEq _ _ h basis)
    (rationalEq_trans (determinant_matMul P D h) (rationalEq_multiply_congr (rationalEq_refl _) block))

#print axioms repeated_det

end LeanProofs.IPRA.Analysis.RationalCoupled
