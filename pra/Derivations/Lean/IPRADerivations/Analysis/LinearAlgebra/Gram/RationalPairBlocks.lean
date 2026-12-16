import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBlockDiagonalCap

/-! # A common scalar factor for two by two block matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockMatrices
open RationalBlockSchur (blk blk_congr subst_blk matEq_vcat_hcat_subMat)
open RationalBlockTriangular (matEq_hcatMat matEq_vcatMat matMul_vcat_left)
open RationalBorderScale (border subst_border)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {B U V h N : PTm n}

def pairBlocks (U V h : PTm n) : PTm n :=
  vcatMat (hcatMat (identityMat h) U h h h) (hcatMat V (identityMat h) h h h) h h (h+h)

ipra_subst pairBlocks [subst_vcatMat,subst_hcatMat,subst_identityMat]

theorem scale_hcat (s X Y m p q : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (hcatMat X Y m p q) m (p+q))
      (hcatMat (scaleMat s X m p) (scaleMat s Y m q) m p q) m (p+q) := by
  have rows (A r : PTm n) : Γ ⊢[PRAAx] matEq (matMul (scaleMat s (identityMat m) m m) A m m r)
      (scaleMat s A m r) m r :=
    matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left A m r))
  exact matEq_trans (matEq_symm (rows _ _)) (matEq_trans (matMul_hcat_right _ X Y m m p q)
    (matEq_hcatMat (rows X p) (rows Y q)))

theorem scale_vcat (s X Y p q m : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (vcatMat X Y p q m) (p+q) m)
      (vcatMat (scaleMat s X p m) (scaleMat s Y q m) p q m) (p+q) m := by
  have cols (A r : PTm n) : Γ ⊢[PRAAx] matEq (matMul A (scaleMat s (identityMat m) m m) r m m)
      (scaleMat s A r m) r m :=
    matEq_trans (scaleMat_mul_left _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right A r m))
  exact matEq_trans (matEq_symm (cols _ _)) (matEq_trans (matMul_vcat_left X Y _ p q m m)
    (matEq_vcatMat (cols X p) (cols Y q)))

theorem diagonal_pair
    (xx : Γ ⊢[PRAAx] matEq (blk B zero zero h) (border N h) h h)
    (yy : Γ ⊢[PRAAx] matEq (blk B one one h) (border N h) h h) :
    Γ ⊢[PRAAx] blockDiagonal B two h N := by
  unfold blockDiagonal
  ipra_enter [hi] with [xx,yy] using [subst_matEq,subst_blk,subst_border]
  refine .orE (Order.lt_succ_cases hi) ?_ ?_
  · refine matEq_congr (blk_congr (.eqRefl _) ?_ ?_ (.eqRefl _))
      (.eqRefl _) (.eqRefl _) (.eqRefl _) xx.wk <;>
        exact ((monus_zero _).eqSymm.eqTrans (Order.le_of_lt_succ Prf.hyp0)).eqSymm
  exact matEq_congr (blk_congr (.eqRefl _) Prf.hyp0.eqSymm Prf.hyp0.eqSymm (.eqRefl _))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) yy.wk

theorem pair_blocks
    (xx : Γ ⊢[PRAAx] matEq (blk B zero zero h) (border N h) h h)
    (xy : Γ ⊢[PRAAx] matEq (blk B zero one h) (scaleMat (natCode N) U h h) h h)
    (yx : Γ ⊢[PRAAx] matEq (blk B one zero h) (scaleMat (natCode N) V h h) h h)
    (yy : Γ ⊢[PRAAx] matEq (blk B one one h) (border N h) h h) :
    Γ ⊢[PRAAx] blockDiagonal B two h N ⋏
      matEq B (scaleMat (natCode N) (pairBlocks U V h) (two*h) (two*h)) (two*h) (two*h) := by
  refine .andI (diagonal_pair xx yy) ?_
  have dim : Γ ⊢[PRAAx] two*h ≐ h+h := by ipra_ring
  ipra_rw [dim] using [subst_matEq,subst_scaleMat,subst_natCode,subst_pairBlocks]
  unfold blk at xx xy yx yy
  ipra_rw [zero_mul h] at xx using [subst_matEq,subst_subMat,subst_border]
  ipra_rw [zero_mul h,one_mul h] at xy using [subst_matEq,subst_subMat,subst_scaleMat,subst_natCode]
  ipra_rw [zero_mul h,one_mul h] at yx using [subst_matEq,subst_subMat,subst_scaleMat,subst_natCode]
  ipra_rw [one_mul h] at yy using [subst_matEq,subst_subMat,subst_border]
  exact matEq_trans (matEq_vcat_hcat_subMat B h h) (matEq_trans
    (matEq_vcatMat (matEq_hcatMat xx xy) (matEq_hcatMat yx yy))
    (matEq_symm (matEq_trans (scale_vcat _ _ _ h h (h+h))
      (matEq_vcatMat (scale_hcat _ _ _ h h h) (scale_hcat _ _ _ h h h)))))

#print axioms pair_blocks

end LeanProofs.IPRA.Analysis.RationalSelectedTests
