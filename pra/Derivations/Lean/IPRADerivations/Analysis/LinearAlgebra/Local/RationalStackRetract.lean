import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceStack
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts

/-! # Composing integral retractions when appending a row

Act on the old rows by U and keep the appended coordinate fixed.
Applying V then retracts the new stack. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCongruenceStack

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (blocks subst_blocks)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_vcat_left matEq_vcatMat matMul_hcat_vcat
  matAdd_congr_matEq matAdd_zero_right matAdd_zero_left matMul_zero_left)
open RationalIntegralBlocks (integerRect integer_mul integer_identity integer_zero integer_vcat integer_hcat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V A T B p m : PTm n}

def keepLast (U p m : PTm n) :=
  blocks U (zeroMat p one) (zeroMat one m) (identityMat one) p one m one

def retract (U V p m : PTm n) := matMul V (keepLast U p m) p (p+one) (m+one)

ipra_subst keepLast [subst_blocks,subst_zeroMat,subst_identityMat]
ipra_subst retract [subst_matMul,subst_keepLast]

theorem integer_retract (iu : Γ ⊢[PRAAx] integerRect U p m)
    (iv : Γ ⊢[PRAAx] integerRect V p (p+one)) :
    Γ ⊢[PRAAx] integerRect (retract U V p m) p (m+one) :=
  integer_mul iv (integer_vcat (integer_hcat iu (integer_zero p one))
    (integer_hcat (integer_zero one m) (integer_identity one)))

theorem keepLast_stack (T B : PTm n)
    (ua : Γ ⊢[PRAAx] matEq (matMul U A p m p) (identityMat p) p p) :
    Γ ⊢[PRAAx] matEq (matMul (keepLast U p m) (stack A T B m p) (p+one) (m+one) p)
      (vcatMat T B p one p) (p+one) p := by
  let D := matMul A T m p p
  have ut := matEq_trans (matEq_symm (matMul_assoc U A T p m p p))
    (matEq_trans (matMul_congr_left T p p p ua) (matMul_id_left T p p))
  refine matEq_trans (matMul_vcat_left _ _ _ p one (m+one) p) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_vcat U _ D B p m one p)
      (matEq_trans (matAdd_congr_matEq ut (matMul_zero_left p one p B)) (matAdd_zero_right T p p))
  exact matEq_trans (matMul_hcat_vcat _ _ D B one m one p)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_left one m p D) (matMul_id_left B one p))
      (matAdd_zero_left B one p))

theorem retract_eq (ua : Γ ⊢[PRAAx] matEq (matMul U A p m p) (identityMat p) p p)
    (vt : Γ ⊢[PRAAx] matEq (matMul V (vcatMat T B p one p) p (p+one) p) (identityMat p) p p) :
    Γ ⊢[PRAAx] matEq (matMul (retract U V p m)
      (vcatMat (matMul A T m p p) B m one p) p (m+one) p) (identityMat p) p p :=
  matEq_trans (matMul_assoc V _ _ p (p+one) (m+one) p)
    (matEq_trans (matMul_congr_right V p (p+one) p (keepLast_stack T B ua)) vt)

#print axioms integer_retract
#print axioms retract_eq

end LeanProofs.IPRA.Analysis.RationalCongruenceStack
