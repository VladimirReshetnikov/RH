import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceStack
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts

/-! # Composing integral retractions when appending a row

Act on the old rows by U and keep the appended coordinate fixed.
Applying V then retracts the new stack. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCongruenceStack

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (extendRows subst_extendRows extendRows_vcat)
open RationalIntegralBlocks (integerRect integer_mul integer_extendRows)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V A T B p m : PTm n}

def keepLast (U p m : PTm n) :=
  extendRows U p m one

def retract (U V p m : PTm n) := matMul V (keepLast U p m) p (p+one) (m+one)

ipra_subst keepLast [subst_extendRows]
ipra_subst retract [subst_matMul,subst_keepLast]

theorem integer_retract (iu : Γ ⊢[PRAAx] integerRect U p m)
    (iv : Γ ⊢[PRAAx] integerRect V p (p+one)) :
    Γ ⊢[PRAAx] integerRect (retract U V p m) p (m+one) :=
  integer_mul iv (integer_extendRows one iu)

theorem keepLast_stack (T B : PTm n)
    (ua : Γ ⊢[PRAAx] matEq (matMul U A p m p) (identityMat p) p p) :
    Γ ⊢[PRAAx] matEq (matMul (keepLast U p m) (stack A T B m p) (p+one) (m+one) p)
      (vcatMat T B p one p) (p+one) p :=
  extendRows_vcat B one (matMul_inverse_pair_left T p ua)

theorem retract_eq (ua : Γ ⊢[PRAAx] matEq (matMul U A p m p) (identityMat p) p p)
    (vt : Γ ⊢[PRAAx] matEq (matMul V (vcatMat T B p one p) p (p+one) p) (identityMat p) p p) :
    Γ ⊢[PRAAx] matEq (matMul (retract U V p m)
      (vcatMat (matMul A T m p p) B m one p) p (m+one) p) (identityMat p) p p :=
  matEq_trans (matMul_replace_right V p (keepLast_stack T B ua)) vt

#print axioms integer_retract
#print axioms retract_eq

end LeanProofs.IPRA.Analysis.RationalCongruenceStack
