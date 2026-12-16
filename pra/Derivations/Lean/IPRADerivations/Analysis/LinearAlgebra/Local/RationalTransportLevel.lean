import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelColumns

/-! # Transporting level lifts by integral column operations

Right multiplication preserves divisibility of the first block and
the homogeneous constraints. The image changes by the same map. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLevelColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockMatrices (subst_hcatMat subst_vcatMat)
open RationalBlockTriangular (subst_zeroMat matMul_vcat_left matEq_vcatMat matMul_zero_left)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C D V W Y Z S T M a b m k p r s : PTm n}

def level (A B C D V Y Z a b m k p M : PTm n) :=
  integerRect Y m p ⋏ integerRect Z k p ⋏
  lifts A B C D V (scaleMat (natCode M) Y m p) Z a b m k p

ipra_subst lifts [subst_matEq,subst_matMul,subst_hcatMat,subst_vcatMat,subst_zeroMat]
ipra_subst level [subst_integerRect,subst_lifts,subst_scaleMat,subst_natCode]

theorem transport_of_level
    (h : Γ ⊢[PRAAx] level A B C D V Y Z a b m k p M)
    (it : Γ ⊢[PRAAx] integerRect T p s)
    (eq : Γ ⊢[PRAAx] matEq (matMul V T b p s) W b s) :
    Γ ⊢[PRAAx] level A B C D W (matMul Y T m p s) (matMul Z T k p s) a b m k s M := by
  unfold level lifts at h
  ipra_rcases h as ⟨iy,iz,ker,img⟩
  have stack := matEq_trans (matMul_vcat_left (Γ := Γ) (scaleMat (natCode M) Y m p) Z T m k p s)
    (matEq_vcatMat (scaleMat_mul_right _ Y T m p s) (matEq_refl _ k s))
  refine .andI (integer_mul iy it) (.andI (integer_mul iz it) (.andI ?_ ?_))
  · refine matEq_trans (matMul_congr_right _ a (m+k) s (matEq_symm stack)) ?_
    refine matEq_trans (matEq_symm (matMul_assoc _ _ T a (m+k) p s)) ?_
    exact matEq_trans (matMul_congr_left T a p s ker) (matMul_zero_left a p s T)
  refine matEq_trans (matMul_congr_right _ b (m+k) s (matEq_symm stack)) ?_
  refine matEq_trans (matEq_symm (matMul_assoc _ _ T b (m+k) p s)) ?_
  exact matEq_trans (matMul_congr_left T b p s img) eq

theorem transport_level
    (h : Γ ⊢[PRAAx] atLevel A B C D V Y Z S a b m k p M r)
    (iz : Γ ⊢[PRAAx] integerRect Z k p)
    (it : Γ ⊢[PRAAx] integerRect T p s)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul V S b p p) T b p s) W b s) :
    Γ ⊢[PRAAx] level A B C D W (matMul Y T m p s) (matMul (matMul Z S k p p) T k p s)
      a b m k s M := by
  unfold atLevel at h
  ipra_rcases h as ⟨is,_,_,iy,_,src⟩
  exact transport_of_level (.andI iy (.andI (integer_mul iz is) src)) it eq

#print axioms transport_of_level
#print axioms transport_level

end LeanProofs.IPRA.Analysis.RationalLevelColumns
