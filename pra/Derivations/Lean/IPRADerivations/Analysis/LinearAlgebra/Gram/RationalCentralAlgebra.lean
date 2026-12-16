import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # Commutation with a scalar given by a positive multiple -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalKroneckerProduct (matKron_congr_matEq matKron_scale_right)
open RationalLevelBasis (cancel_scale)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric isRatAlg inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h W M δ : PTm n}

theorem linear_commutes (J N : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (reg : Γ ⊢[PRAAx] inRegAlg E a h W) (hm : Γ ⊢[PRAAx] le one M)
    (eq : Γ ⊢[PRAAx] matEq W (scaleMat (natCode M) δ h h) h h) :
    let K := blockMetric δ N h
    let P := linear E J N N h
    let r := N*h
    Γ ⊢[PRAAx] matEq (matMul K P r r r) (matMul P K r r r) r r := by
  intro K P r
  have scaled := matEq_trans (matKron_congr_matEq (matEq_refl (identityMat N) N N) eq)
    (matKron_scale_right (natCode M) _ _ N N h h)
  refine cancel_scale hm (matEq_trans (matEq_symm (scaleMat_mul_right _ K P r r r)) ?_)
  refine matEq_trans (matEq_symm (matMul_congr_left P r r r scaled)) ?_
  refine matEq_trans (matEq_symm (linear_scalar J N N alg reg)) ?_
  exact matEq_trans (matMul_congr_right P r r r scaled) (scaleMat_mul_left _ P K r r r)

#print axioms linear_commutes

end LeanProofs.IPRA.Analysis.RationalSplitColumn
