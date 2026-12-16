import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorSelect

/-! # Tensoring each column with a fixed vector -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalKroneckerProduct (matKron subst_matKron)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inject (m h z : PTm n) := matKron (identityMat m) z m m h one

ipra_subst inject [subst_matKron,subst_identityMat]

end LeanProofs.IPRA.Analysis.RationalSplitColumn
