import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCenteredProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepeatedIdentity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFourSquareFactor

/-! # A four-copy orthonormal basis for the centered coordinate space

Normalize a four-squares matrix by q and use it in the first block row.
The other rows use only the additional divisor q−1. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr)
open RationalBlockMatrices (hcatMat)
open RationalDeterminantOrder (allOnes)
open RationalDivision (reciprocal subst_reciprocal rationalEq_refl rationalEq_of_eq)
open RationalKroneckerProduct (matKron subst_matKron matMul_congr_matEq matKron_scale_left
  matKron_sub_left matKron_id)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq transpose_scaleMat)
open RationalNaturalScaling (divide_scale)
open RationalQuaternion (factor subst_factor factor_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d m s q : PTm n}

theorem pred_positive (hq : Γ ⊢[PRAAx] le two q) : Γ ⊢[PRAAx] le one (pred q) := by
  have e := Common.pos_of_two_le hq
  exact le_of_add_le_add_right (c := one)
    (le_congr (succ_eq_add_one one) (e.eqTrans (succ_eq_add_one _)) hq)

theorem row_width (d : PTm n) (e : Γ ⊢[PRAAx] q ≐ succ s) :
    Γ ⊢[PRAAx] d+s*d ≐ q*d := by
  ipra_rw [e]
  ipra_ring

def top (U q m : PTm n) := scaleMat (reciprocal (natCode q))
  (matMul (factor q) U (num 4) (num 4) m) (num 4) m

def contrast (q : PTm n) :=
  let d := num 4
  let s := pred q
  let U := row s d
  frame U (top U q (s*d)) d (s*d) s

ipra_subst top [subst_scaleMat,subst_reciprocal,subst_natCode,subst_matMul,subst_factor]
ipra_subst contrast [subst_frame,subst_top,subst_row]

theorem top_gram (U m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let X := top U q m
    Γ ⊢[PRAAx] matEq (scaleMat (natCode q)
      (matMul (transpose X (num 4) m) X m (num 4) m) m m)
      (matMul (transpose U (num 4) m) U m (num 4) m) m m := by
  intro X
  let d : PTm n := num 4
  let H := factor q
  let V := matMul H U d d m
  let a := natCode q
  have eq : Γ ⊢[PRAAx] matEq (matMul (transpose H d d) X d d m) U d m := by
    refine matEq_trans (scaleMat_mul_left _ _ _ _ _ _) ?_
    refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) ?_) (divide_scale q U d m hq)
    exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ (factor_gram _))
        (matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
          (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ _ _))))
  have t : Γ ⊢[PRAAx] matEq (scaleMat a (transpose X d m) m d)
      (matMul (transpose U d m) (transpose H d d) m d d) m d :=
    matEq_trans (matEq_symm (transpose_scaleMat _ _ _ _))
      (matEq_trans (transpose_congr_matEq (scale_divide V d m hq)) (transpose_matMul _ _ _ _ _))
  exact matEq_trans (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)) (matEq_trans
    (matMul_congr_left X m d m t) (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matMul_congr_right _ _ _ _ eq)))

theorem centered_row (d : PTm n) (e : Γ ⊢[PRAAx] q ≐ succ s) :
    let R := hcatMat (identityMat d) (row s d) d d (s*d)
    Γ ⊢[PRAAx] matEq (matSub (identityMat (q*d)) (scaleMat (reciprocal (natCode q))
      (matMul (transpose R d (q*d)) R (q*d) d (q*d)) (q*d) (q*d)) (q*d) (q*d))
      (matKron (center q) (identityMat d) q q d d) (q*d) (q*d) := by
  intro R
  have h : Γ ⊢[PRAAx] matEq R (row q d) d (q*d) := by
    ipra_rw [← row_width d e,e] using [subst_matEq,subst_row]
    exact extended_row s d
  refine matEq_trans ?_ (matEq_symm (matKron_sub_left _ _ _ _ _ _ _))
  refine matSub_congr_matEq (matEq_symm (matKron_id _ _)) ?_
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _)
    (matEq_trans (matMul_congr_matEq (transpose_congr_matEq h) h) (row_gram q d)))
      (matEq_symm (matKron_scale_left _ _ _ _ _ _ _))

-- Change the width in the Gram identities before forming the complementary projector.
private theorem frame_at_width {F R b : PTm n}
    (width : Γ ⊢[PRAAx] d+m ≐ b) (hq : Γ ⊢[PRAAx] le one q)
    (rr : Γ ⊢[PRAAx] matEq (matMul R (transpose R d (d+m)) d (d+m) d)
      (scaleMat (natCode q) (identityMat d) d d) d d)
    (hf : Γ ⊢[PRAAx] matEq (matMul R F d (d+m) m) (RationalBlockTriangular.zeroMat d m) d m ⋏
      matEq (matMul (transpose F (d+m) m) F m (d+m) m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (transpose F b m) F m b m) (identityMat m) m m ⋏
      matEq (matMul F (transpose F b m) b m b)
        (matSub (identityMat b) (scaleMat (reciprocal (natCode q))
          (matMul (transpose R d b) R b d b) b b) b b) b b := by
  ipra_rw [width] at rr using [subst_matEq,subst_matMul,subst_transpose]
  ipra_rw [width] at hf using [subst_matEq,subst_matMul,subst_transpose]
  exact .andI hf.andE₂ (complement width.eqSymm hq rr hf.andE₁ hf.andE₂)

theorem contrast_laws (hq : Γ ⊢[PRAAx] le two q) :
    let d := num 4
    let k := pred q*d
    let F := contrast q
    Γ ⊢[PRAAx] matEq (matMul (transpose F (q*d) k) F k (q*d) k) (identityMat k) k k ⋏
      matEq (matMul F (transpose F (q*d) k) (q*d) k (q*d))
        (matKron (center q) (identityMat d) q q d d) (q*d) (q*d) := by
  intro d k F
  let s := pred q
  let U := row s d
  let X := top U q k
  have e := Common.pos_of_two_le hq
  have hs := pred_positive hq
  have hq1 := le_trans Common.one_le_two hq
  have scalar := rationalEq_of_eq (natCode_congr e.eqSymm)
  have hu := row_norm (Γ := Γ) s d
  have hx : Γ ⊢[PRAAx] matEq (scaleMat (natCode (succ s))
      (matMul (transpose X d k) X k d k) k k) (matMul (transpose U d k) U k d k) k k :=
    matEq_trans (scaleMat_congr_matEq scalar (matEq_refl _ _ _)) (top_gram U k hq1)
  have rr := matEq_trans (full_row hu)
    (scaleMat_congr_matEq scalar (matEq_refl (identityMat d) d d))
  have laws := frame_at_width (F := F) (row_width d e) hq1 rr (centered_gram hs hu hx)
  exact .andI laws.andE₁ (matEq_trans laws.andE₂ (centered_row d e))

#print axioms top_gram
#print axioms centered_row
#print axioms contrast_laws

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
