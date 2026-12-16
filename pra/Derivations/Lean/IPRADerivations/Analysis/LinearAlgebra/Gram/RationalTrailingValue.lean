import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTrailingSolution
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTrailingProduct

/-! # Recovering the last coordinate from the inverse block

In the regular representation the last coordinate of the
scaled solution is the bottom right entry of the inverse
times the field determinant. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalBlockMatrices (subMat vcatMat subst_subMat)
open RationalBlockSchur (blk)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalStarAlgebraTraceForm (algMul algCoords algCoords_regRep regRep regRep_algMul)
open RationalTrailingMinor (full previous columns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h M x t : PTm n}

theorem previous_value (field : Γ ⊢[PRAAx] isRatField E a h)
    (coord : Γ ⊢[PRAAx] matEq (blk (ratInv M ((t+one)*h)) t t h) (regRep E h x) h h) :
    Γ ⊢[PRAAx] matEq (previous E a M t h) (algMul E h x (full a M t h)) h one := by
  let b := (t+one)*h
  let P := ratInv M b
  let δ := full a M t h
  let D := regRep E h δ
  let R := vcatMat (zeroMat (t*h) h) D (t*h) h h
  have dim : Γ ⊢[PRAAx] b ≐ t*h+h := by unfold b; ipra_ring
  have tail : Γ ⊢[PRAAx] matEq (subMat (matMul P R b b h) (t*h) zero h h)
      (matMul (subMat P (t*h) (t*h) h h) D h h h) h h := by
    ipra_rw [dim] using [subst_matEq,subst_subMat,subst_matMul]
    exact trailing_product P D (t*h) h h
  have result := matEq_trans tail (matEq_trans (matMul_congr_left D h h h coord)
    (matEq_symm (regRep_algMul E a h x δ field.andE₁.andE₁)))
  exact matEq_trans (matMul_congr_left a h h one result)
    (algCoords_regRep E a h _ field.andE₁.andE₁)

#print axioms previous_value

end LeanProofs.IPRA.Analysis.RationalCoupled
