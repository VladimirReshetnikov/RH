import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnList
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScaling

/-! # Companion matrix for coefficients in Horner order

Column j shifts the j-th basis vector forward and subtracts the
coefficient at j + 1 times the first basis vector. The shift
vanishes in the last column. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalColumnList (pack subst_pack column)
open RationalMatrixAlgebra (matEq matEq_trans matEq_of_eq identityMat subst_identityMat condVal subst_condVal)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalOrthogonalBasis (colVec subst_colVec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d j : PTm n}

private def companionBody (F : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  let y := sndT (var 1)
  let i := succ (var 0)
  matSub (condVal (eqb i d) (zeroMat d one) (colVec (identityMat d) d i))
    (scaleMat (inst2 F i y) (colVec (identityMat d) d zero) d one) d one

def hornerCompanion (F : PTm 2) (d y : PTm n) :=
  pack (companionBody F) d d (pairT d y)

ipra_subst hornerCompanion [subst_pack]

theorem hornerCompanion_column (F : PTm 2) (y : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matEq (colVec (hornerCompanion F d y) d j)
      (matSub (condVal (eqb (succ j) d) (zeroMat d one) (colVec (identityMat d) d (succ j)))
        (scaleMat (inst2 F (succ j) y) (colVec (identityMat d) d zero) d one) d one) d one := by
  refine matEq_trans (column (companionBody F) d (pairT d y) hj) (matEq_of_eq ?_)
  ipra_eval! [companionBody,subst_matSub,subst_condVal,subst_eqb,subst_zeroMat,
    subst_colVec,subst_identityMat,subst_scaleMat,subst_inst2]

#print axioms subst_hornerCompanion
#print axioms hornerCompanion_column

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
