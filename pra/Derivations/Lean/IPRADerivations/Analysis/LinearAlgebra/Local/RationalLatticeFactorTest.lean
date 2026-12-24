import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport

/-! # Integral right factors pass the lattice column test

Each column of the factor supplies integral coordinates for the
corresponding column of the product. The right factor may be rectangular. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIndependentColumns (column_mul)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul subst_matEq subst_matMul)
open RationalStarAlgebraTraceForm (colOfMat_congr_matEq subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A G T d r : PTm n}

theorem columns_of_factor (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ig : Γ ⊢[PRAAx] integerRect G d r) (it : Γ ⊢[PRAAx] integerRect T d r)
    (eq : Γ ⊢[PRAAx] matEq (matMul A T d d r) G d r) :
    Γ ⊢[PRAAx] columnsIn A G d r := by
  ipra_enter [hj] with [ia,nz,hd,ig,it,eq] using [columnsIn,subst_latticeMem,
    subst_colOfMat,subst_integerRect,subst_weight,subst_matEq,subst_matMul]
  ipra_scope j _ _ shifting [A,T,d,r]
  refine code_zero_of_product ia nz hd (integer_column ig hj) (integer_column it hj) ?_
  exact matEq_symm (matEq_trans (column_mul A' T' d' d' r' j hj) (colOfMat_congr_matEq eq hj))

#print axioms columns_of_factor

end LeanProofs.IPRA.Analysis.RationalCosetCode
