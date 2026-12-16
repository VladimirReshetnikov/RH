import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Tensor products of Euclidean Gram matrices and scaled right inverses -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl rationalEq_of_eq)
open RationalKroneckerProduct (matKron matKron_id matKron_scale_left matKron_scale_right
  metricGram_matKron matKron_congr_matEq matMul_matKron)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B W V N M m k : PTm n}

theorem tensor_gram (X Y p m q k : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (p*q)) (matKron X Y p m q k) (p*q) (m*k))
      (matKron (metricGram (identityMat p) X p m) (metricGram (identityMat q) Y q k) m m k k)
      (m*k) (m*k) :=
  matEq_trans (metricGram_congr_matEq (matEq_symm (matKron_id p q)) (matEq_refl _ (p*q) (m*k)))
    (metricGram_matKron (identityMat p) (identityMat q) X Y p m q k)

theorem tensor_border (N M m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (border N m) (border M k) m m k k)
      (border (N*M) (m*k)) (m*k) (m*k) := by
  refine matEq_trans (matKron_scale_left (natCode N) _ _ m m k k) ?_
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _)
    (matKron_scale_right (natCode M) _ _ m m k k)) ?_
  exact matEq_trans (scaleMat_scaleMat _ _ _ (m*k) (m*k))
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply N M)) (matKron_id m k))

theorem tensor_scaled (ha : Γ ⊢[PRAAx] matEq (matMul A W m m m) (border N m) m m)
    (hb : Γ ⊢[PRAAx] matEq (matMul B V k k k) (border M k) k k) :
    Γ ⊢[PRAAx] matEq (matMul (matKron A B m m k k) (matKron W V m m k k) (m*k) (m*k) (m*k))
      (border (N*M) (m*k)) (m*k) (m*k) :=
  matEq_trans (matMul_matKron A B W V m m m k k k)
    (matEq_trans (matKron_congr_matEq ha hb) (tensor_border N M m k))

#print axioms tensor_gram
#print axioms tensor_scaled

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
