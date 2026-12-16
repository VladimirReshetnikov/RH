import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur

/-! # Last rows of a product with a column supported at the end -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalBlockMatrices (vcatMat subMat)
open RationalBlockSchur (matEq_vcat_hcat_subMat)
open RationalBlockTriangular (zeroMat matMul_vcat_left matMul_hcat_vcat
  matAdd_congr_matEq matMul_zero_right matAdd_zero_left)
open RationalLocalDefect (matEq_subMat matEq_subMat_vcat_bot)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trailing_product (A X p h k : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (matMul A (vcatMat (zeroMat p k) X p h k) (p+h) (p+h) k) p zero h k)
      (matMul (subMat A p p h h) X h h k) h k := by
  have prod := matEq_trans (matMul_congr_left (vcatMat (zeroMat p k) X p h k) (p+h) (p+h) k
    (matEq_vcat_hcat_subMat (Γ := Γ) A p h)) (matMul_vcat_left _ _ _ p h (p+h) k)
  have col := le_congr (zero_add k).eqSymm (.eqRefl _) (le_refl (Γ := Γ) k)
  refine matEq_trans (matEq_subMat (le_refl _) col prod) ?_
  refine matEq_trans (matEq_subMat_vcat_bot _ _ p h k) ?_
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ h p h k) ?_
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) (matEq_refl _ h k))
    (matAdd_zero_left _ h k)

#print axioms trailing_product

end LeanProofs.IPRA.Analysis.RationalCoupled
