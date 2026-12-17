import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldRowRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagOccurrence

/-! # Normalizing a nonzero row of field coefficients

For a nonzero field row C the projection C C⁻ has full rank and
is therefore the identity. Apply the resulting right inverse to
a common column equation to prescribe a whole identity block. -/

set_option autoImplicit false
set_option maxHeartbeats 790000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockTriangular (zeroMat matMul_vcat_left matEq_vcatMat)
open RationalInnerInverse (inverse inner)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C D h k A B d j : PTm n}

namespace RationalBlockRank

theorem row_right_inverse (field : Γ ⊢[PRAAx] isRatField E a h)
    (row : Γ ⊢[PRAAx] isBlockAlgMat E a one k h C)
    (nz : Γ ⊢[PRAAx] neg (matEq C (zeroMat h (k*h)) h (k*h))) :
    Γ ⊢[PRAAx] matEq (matMul C (inverse C h (k*h)) h (k*h) h) (identityMat h) h h := by
  let L := inverse C h (k*h)
  let P := matMul C L h (k*h) h
  have fix := matEq_trans (matMul_assoc C L C h (k*h) h (k*h)) (inner (Γ := Γ) C h (k*h))
  have invertible := (row_factor field row (matEq_symm fix)).orE
    (.botE _ (nz.wk.impE Prf.hyp0)) Prf.hyp0
  have idem := matEq_trans (matEq_symm (matMul_assoc P C L h h (k*h) h))
    (matMul_congr_left L h (k*h) h fix)
  have inv := ratInv_mul_right P h invertible
  exact matEq_trans (matEq_symm (matMul_id_right P h h))
    (matEq_trans (matMul_congr_right P h h h (matEq_symm inv))
      (matEq_trans (matEq_symm (matMul_assoc P P (ratInv P h) h h h h))
        (matEq_trans (matMul_congr_left _ _ _ _ idem) inv)))

#print axioms row_right_inverse

end RationalBlockRank

namespace RationalTailSystem

theorem solvable_of_field_row (field : Γ ⊢[PRAAx] isRatField E a h)
    (row : Γ ⊢[PRAAx] isBlockAlgMat E a one k h C)
    (nz : Γ ⊢[PRAAx] neg (matEq C (zeroMat h (k*h)) h (k*h)))
    (ok : Γ ⊢[PRAAx] occurs A B C D d j h (k*h)) :
    Γ ⊢[PRAAx] solvable A B d j h (j+h) := by
  let L := inverse C h (k*h)
  have first := RationalBlockRank.row_right_inverse field row nz
  have eq := matMul_congr_left L d (k*h) h (occurrence_columns ok)
  have prod := matEq_trans (matEq_symm (matMul_assoc A _ L d (j+h) (k*h) h))
    (matEq_trans eq (matMul_assoc B _ L d (j+h) (k*h) h))
  have cols (U : PTm n) := matEq_trans (matMul_vcat_left U C L j h (k*h) h)
    (matEq_vcatMat (matEq_refl _ _ _) first)
  exact necessary (matEq_trans (matMul_congr_right A d (j+h) h (matEq_symm (cols _))) prod)

#print axioms solvable_of_field_row

end RationalTailSystem
end LeanProofs.IPRA.Analysis
