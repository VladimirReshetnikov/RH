import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Determinant after replacing the last rows

For D = [A; B], the row replacement acts by a lower triangular
block matrix with lower rows P D⁻¹. The prescribed columns Y
read its last diagonal block as P Y. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockTriangular (zeroMat matEq_hcatMat matEq_vcatMat matMul_vcat_left
  determinant_blockLowerTri_id_left)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_refl)
open RationalKernelProduct (recover_last)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B P Y u v d : PTm n}

private theorem replace_square (P : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (vcatMat A B u v (u+v)) (u+v)))
    (top : Γ ⊢[PRAAx] matEq (matMul A Y u (u+v) v) (zeroMat u v) u v)
    (bot : Γ ⊢[PRAAx] matEq (matMul B Y v (u+v) v) (identityMat v) v v) :
    Γ ⊢[PRAAx] rationalEq (determinant (vcatMat A P u v (u+v)) (u+v))
      (multiply (determinant (matMul P Y v (u+v) v) v)
        (determinant (vcatMat A B u v (u+v)) (u+v))) := by
  let m := u+v
  let D := vcatMat A B u v m
  let Q := matMul P (ratInv D m) v m m
  have image := matEq_trans (matMul_vcat_left A B Y u v m v) (matEq_vcatMat top bot)
  have read : Γ ⊢[PRAAx] matEq (matMul Q D v m m) P v m :=
    matEq_trans (matMul_assoc P _ D v m m m) (matEq_trans
      (matMul_congr_right P v m m (ratInv_mul_left D m nz)) (matMul_id_right P v m))
  have row := matEq_trans (matMul_congr_left Y v m v (matEq_symm read))
    (matEq_trans (matMul_assoc Q D Y v m m v) (matMul_congr_right Q v m v image))
  have split := matEq_hcat_subMat (Γ := Γ) Q v u v
  have last := matEq_trans row (matEq_trans (matMul_congr_left _ v m v split)
    (recover_last _ _ u v))
  have coefficients := matEq_trans split (matEq_hcatMat (matEq_refl _ v u) (matEq_symm last))
  have lower := matEq_trans (matMul_congr_left D v m m (matEq_symm coefficients)) read
  have factor := matEq_trans (matMul_vcat_left _ _ D u v m m)
    (matEq_vcatMat (RationalBlockPartitions.top A B u v m) lower)
  refine rationalEq_trans (determinant_congr_matEq _ _ _ (matEq_symm factor))
    (rationalEq_trans (determinant_matMul _ D m) ?_)
  exact rationalEq_multiply_congr (determinant_blockLowerTri_id_left _ _ u v) (rationalEq_refl _)

theorem replace_rows (dim : Γ ⊢[PRAAx] d ≐ u+v)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (vcatMat A B u v d) d))
    (top : Γ ⊢[PRAAx] matEq (matMul A Y u d v) (zeroMat u v) u v)
    (bot : Γ ⊢[PRAAx] matEq (matMul B Y v d v) (identityMat v) v v) :
    Γ ⊢[PRAAx] rationalEq (determinant (vcatMat A P u v d) d)
      (multiply (determinant (matMul P Y v d v) v) (determinant (vcatMat A B u v d) d)) := by
  ipra_rw [dim] at nz using [subst_nonzero,subst_determinant,subst_vcatMat]
  ipra_rw [dim] at top using [subst_matEq,subst_matMul]
  ipra_rw [dim] at bot using [subst_matEq,subst_matMul]
  ipra_rw [dim] using [subst_rationalEq,subst_multiply,subst_determinant,subst_vcatMat,subst_matMul]
  exact replace_square P nz top bot

#print axioms replace_rows

end LeanProofs.IPRA.Analysis.RationalMetricGraph
