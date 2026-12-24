import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSeparabilityFilter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Left regular multiplication through a separability filter

A regular multiplier on the input commutes with each left coefficient.
The right coefficients and the input need no commutation hypotheses. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_right)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right)
open RationalStarAlgebraTraceForm (colOfMat isCommRatAlg subst_isCommRatAlg regRep subst_regRep
  regRep_comm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d : PTm n}

private theorem sandwich_regular (A B P j U : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) :
    Γ ⊢[PRAAx] matEq (sandwich E d A B (matMul (regRep E d U) P d d d) j)
      (matMul (regRep E d U) (sandwich E d A B P j) d d d) d d := by
  let X := regRep E d (colOfMat A j d)
  let Y := regRep E d (colOfMat B j d)
  exact ipra_chain matEq_trans [
    matMul_congr_right X d d d (matMul_assoc (regRep E d U) P Y d d d d),
    matMul_replace_left (matMul P Y d d d) d (regRep_comm E e d (colOfMat A j d) U comm),
    matMul_assoc (regRep E d U) X (matMul P Y d d d) d d d d]

theorem filtered_regular (A B P j U : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) :
    Γ ⊢[PRAAx] matEq (filtered E d A B (matMul (regRep E d U) P d d d) j)
      (matMul (regRep E d U) (filtered E d A B P j) d d d) d d := by
  ipra_binduct j using [subst_matEq,subst_filtered,subst_matMul,subst_regRep]
  · ipra_rw* [filtered_zero] using [subst_matEq,subst_matMul]
    exact matEq_symm (matMul_zero_right _ _ _ _)
  · ipra_step [ih] with [comm] using [subst_matEq,subst_filtered,subst_matMul,subst_regRep,
      subst_isCommRatAlg]
    ipra_rw* [filtered_succ] using [subst_matEq,subst_matMul]
    exact matEq_trans (matAdd_congr_matEq ih (sandwich_regular _ _ _ _ _ comm))
      (matEq_symm (matMul_add_right _ _ _ _ _ _))

#print axioms filtered_regular

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
