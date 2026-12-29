import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationBasis

/-! # Normalized evaluation rows on a multiplication table

The row and the unit column are locally integral. The row takes the
value one on the unit and is a common left eigenrow of the basis
matrices at the same precision. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalMatrixAlgebra
open RationalMatrixValuation (actsLeft subst_actsLeft modAt subst_modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k T h L a : PTm n}

def unitBasisEigenrow (p k E u h L : PTm n) :=
  integralRect p u h one ⋏ integralRect p L one h ⋏
  modAt p k (matMul L u one h one) (identityMat one) one one ⋏ basisEigenrow p k E h L

ipra_subst unitBasisEigenrow [subst_integralRect,subst_modAt,subst_matMul,subst_identityMat,
  subst_basisEigenrow]

theorem hasLeftValue_of_actsLeft (act : Γ ⊢[PRAAx] actsLeft p k T L h one a) :
    Γ ⊢[PRAAx] hasLeftValue p k T h L := by
  unfold hasLeftValue
  ipra_witness a using [subst_actsLeft]
  exact act

#print axioms subst_unitBasisEigenrow
#print axioms hasLeftValue_of_actsLeft

end LeanProofs.IPRA.Analysis.RationalSplitColumn
