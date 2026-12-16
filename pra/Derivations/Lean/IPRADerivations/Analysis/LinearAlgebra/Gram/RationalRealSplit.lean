import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional

/-! # A basis of fixed columns from an involution

Select independent columns of I+C in the Euclidean metric. The
factorization gives a left inverse and a spanning matrix at once.
A map anticommuting with C takes the selected basis to the
negative eigenspace. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalBlockTriangular (matAdd matNeg matAdd_congr_matEq matAdd_comm matNeg_congr_matEq)
open RationalIndependentColumns (selectedRank selected_factorization columnSelector reader coordinates)
open RationalLocalExceptional (matMul_add_right matMul_neg_left)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (absorbBasis)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C J h f : PTm n}

def realDimension (C h : PTm n) :=
  selectedRank (identityMat h) (matAdd (identityMat h) C h h) h h

def realPart (C h : PTm n) :=
  absorbBasis (identityMat h) zero (matAdd (identityMat h) C h h) h zero h

def realLeft (C h : PTm n) :=
  reader (identityMat h) (matAdd (identityMat h) C h h) h h (realDimension C h)

theorem fixed_columns (inv : Γ ⊢[PRAAx] matEq (matMul C C h h h) (identityMat h) h h) :
    let k := realDimension C h
    let B := realPart C h
    let L := realLeft C h
    let W := matAdd (identityMat h) C h h
    Γ ⊢[PRAAx] matEq (matMul C B h h k) B h k ⋏
      matEq (matMul B (matMul L W k h h) h k h) W h h ⋏
      matEq (matMul L B k h k) (identityMat k) k k := by
  intro k B L W
  let I := identityMat h
  let S := columnSelector I W h h k
  have fact := selected_factorization I W h h (RationalIdentityMetric.sym (Γ := Γ) h)
    (RationalIdentityMetric.pivots h)
  have fixed := matEq_trans (matMul_add_right C I C h h h)
    (matEq_trans (matAdd_congr_matEq (matMul_id_right C h h) inv) (matAdd_comm C I h h))
  refine .andI ?_ fact.andE₂
  refine matEq_trans (matMul_congr_right C h h k (matEq_symm fact.andE₁)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc C W S h h h k))
    (matEq_trans (matMul_congr_left S h h k fixed) fact.andE₁)

theorem anti_columns
    (swap : Γ ⊢[PRAAx] matEq (matMul C A h h h) (matNeg (matMul A C h h h) h h) h h)
    (fix : Γ ⊢[PRAAx] matEq (matMul C J h h f) J h f) :
    Γ ⊢[PRAAx] matEq (matMul C (matMul A J h h f) h h f) (matNeg (matMul A J h h f) h f) h f :=
  matEq_trans (matEq_symm (matMul_assoc C A J h h h f))
    (matEq_trans (matMul_congr_left J h h f swap) (matEq_trans (matMul_neg_left _ J h h f)
      (matNeg_congr_matEq (matEq_trans (matMul_assoc A C J h h h f) (matMul_congr_right A h h f fix)))))

#print axioms fixed_columns
#print axioms anti_columns

end LeanProofs.IPRA.Analysis.RationalCoupled
