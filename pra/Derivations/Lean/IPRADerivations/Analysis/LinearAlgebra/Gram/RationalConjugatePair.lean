import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # A pair of multiplication matrices interchanged by conjugation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg)
open RationalMatrixAlgebra

variable {n : ℕ}

def conjugatePair (E a C h A B : PTm n) :=
  inRegAlg E a h A ⋏ inRegAlg E a h B ⋏
    matEq (matMul C A h h h) (matMul B C h h h) h h

ipra_subst conjugatePair [subst_inRegAlg,subst_matEq,subst_matMul]

#print axioms subst_conjugatePair

end LeanProofs.IPRA.Analysis.RationalNormRows
