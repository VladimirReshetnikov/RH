import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerProducts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnUnitary

/-! # Coordinate inclusions for a split quadratic space -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra

variable {n : ℕ}

def headIn (p b : PTm n) := stack (identityMat p) (zeroMat b p) (zeroMat p p) p b p
def bodyIn (p b : PTm n) := stack (zeroMat p b) (identityMat b) (zeroMat p b) p b b
def footIn (p b : PTm n) := stack (zeroMat p p) (zeroMat b p) (identityMat p) p b p

ipra_subst headIn [subst_stack,subst_identityMat,subst_zeroMat]
ipra_subst bodyIn [subst_stack,subst_identityMat,subst_zeroMat]
ipra_subst footIn [subst_stack,subst_identityMat,subst_zeroMat]

end LeanProofs.IPRA.Analysis.RationalSplitColumn
