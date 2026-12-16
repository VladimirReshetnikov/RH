import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts

/-! # Refinement of an integral coordinate map

Replacing the first block V of [V, Z] by a spanning family F acts on
the first coordinates by T, where F T = V, and fixes the last coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitRefinement

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockPartitions (blocks subst_blocks product_row)
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_hcatMat matMul_zero_right
  matAdd_congr_matEq matAdd_zero_right matAdd_zero_left)
open RationalIntegralBlocks (integerRect integer_mul integer_identity integer_zero integer_vcat integer_hcat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V Z U W F T a s p q m : PTm n}

def rectangularBlock (T s p q : PTm n) :=
  blocks T (zeroMat s q) (zeroMat q p) (identityMat q) s q p q

def refineMap (T U s p q m : PTm n) :=
  matMul (rectangularBlock T s p q) U (s+q) (p+q) m

ipra_subst rectangularBlock [subst_blocks,subst_zeroMat,subst_identityMat]
ipra_subst refineMap [subst_matMul,subst_rectangularBlock]

theorem integer_block (q : PTm n) (it : Γ ⊢[PRAAx] integerRect T s p) :
    Γ ⊢[PRAAx] integerRect (rectangularBlock T s p q) (s+q) (p+q) :=
  integer_vcat (integer_hcat it (integer_zero s q)) (integer_hcat (integer_zero q p) (integer_identity q))

theorem block_eq (Z q : PTm n) (ft : Γ ⊢[PRAAx] matEq (matMul F T a s p) V a p) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat F Z a s q) (rectangularBlock T s p q) a (s+q) (p+q))
      (hcatMat V Z a p q) a (p+q) := by
  refine matEq_trans (product_row F Z T _ _ _ a s q p q) (matEq_hcatMat ?_ ?_)
  · exact matEq_trans (matAdd_congr_matEq ft (matMul_zero_right a q p Z)) (matAdd_zero_right V a p)
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_right a s q F) (matMul_id_right Z a q))
    (matAdd_zero_left Z a q)

theorem refinement
    (src : Γ ⊢[PRAAx] matEq (matMul (hcatMat V Z a p q) U a (p+q) m) W a m)
    (ft : Γ ⊢[PRAAx] matEq (matMul F T a s p) V a p)
    (iu : Γ ⊢[PRAAx] integerRect U (p+q) m)
    (it : Γ ⊢[PRAAx] integerRect T s p) :
    Γ ⊢[PRAAx] integerRect (refineMap T U s p q m) (s+q) m ⋏
      matEq (matMul (hcatMat F Z a s q) (refineMap T U s p q m) a (s+q) m) W a m := by
  refine .andI (integer_mul (integer_block q it) iu) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ _ U a (s+q) (p+q) m))
    (matEq_trans (matMul_congr_left U a (p+q) m (block_eq Z q ft)) src)

#print axioms refinement

end LeanProofs.IPRA.Analysis.RationalSplitRefinement
