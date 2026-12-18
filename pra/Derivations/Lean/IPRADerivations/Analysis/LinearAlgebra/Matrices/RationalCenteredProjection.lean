import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCenteredFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi

/-! # Complementary projections from a complete orthonormal frame -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (block_rows)
open RationalBlockTriangular
open RationalDivision (reciprocal rationalEq_refl)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq
  scaleMat_eq_mul_left)
open RationalLocalJacobi (matMul_vcat_hcat_blocks matEq_blocks)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalMatrixValuation (sub_of_sum)
open RationalNaturalScaling (divide_scale scale_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R F U X d m s r b : PTm n}

/-- Complete an orthonormal family with a perpendicular family of rows of
squared length s. The result does not require a square root of s. -/
theorem complement (dim : Γ ⊢[PRAAx] b ≐ d+m) (hs : Γ ⊢[PRAAx] le one s)
    (rr : Γ ⊢[PRAAx] matEq (matMul R (transpose R d b) d b d)
      (scaleMat (natCode s) (identityMat d) d d) d d)
    (rf : Γ ⊢[PRAAx] matEq (matMul R F d b m) (zeroMat d m) d m)
    (ff : Γ ⊢[PRAAx] matEq (matMul (transpose F b m) F m b m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul F (transpose F b m) b m b)
      (matSub (identityMat b) (scaleMat (reciprocal (natCode s))
        (matMul (transpose R d b) R b d b) b b) b b) b b := by
  let c := reciprocal (natCode s)
  let L := scaleMat c R d b
  let V := transpose R d b
  let W := transpose F b m
  have lv : Γ ⊢[PRAAx] matEq (matMul L V d b d) (identityMat d) d d :=
    matEq_trans (scaleMat_mul_right _ _ _ _ _ _) (matEq_trans
      (scaleMat_congr_matEq (rationalEq_refl _) rr) (divide_scale _ _ _ _ hs))
  have lf : Γ ⊢[PRAAx] matEq (matMul L F d b m) (zeroMat d m) d m :=
    matEq_trans (scaleMat_mul_right _ _ _ _ _ _) (matEq_trans
      (scaleMat_congr_matEq (rationalEq_refl _) rf)
      (matEq_trans (scaleMat_eq_mul_left _ _ _ _) (matMul_zero_right _ _ _ _)))
  have wv : Γ ⊢[PRAAx] matEq (matMul W V m b d) (zeroMat m d) m d :=
    matEq_trans (matEq_symm (transpose_matMul _ _ _ _ _))
      (matEq_trans (transpose_congr_matEq rf) (transpose_zeroMat _ _))
  have left : Γ ⊢[PRAAx] matEq (matMul (vcatMat L W d m b) (hcatMat V F b d m) (d+m) b (d+m))
      (identityMat (d+m)) (d+m) (d+m) :=
    matEq_trans (matMul_vcat_hcat_blocks _ _ _ _ _ _ _ _ _) (matEq_trans
      (matEq_blocks lv lf wv ff) (matEq_symm (matEq_trans (matEq_identityMat_blockDiag _ _)
        (block_rows _ _ _ _))))
  refine matEq_symm (sub_of_sum ?_)
  exact matEq_trans (matAdd_comm _ _ _ _) (matEq_trans
    (matAdd_congr_matEq (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)) (matEq_refl _ _ _))
    (matEq_trans (matEq_symm (matMul_hcat_vcat V F L W b d m b)) (right_of_equal_width dim left)))

theorem full_row (hu : Γ ⊢[PRAAx] matEq (matMul U (transpose U d m) d m d)
    (scaleMat (natCode s) (identityMat d) d d) d d) :
    let R := hcatMat (identityMat d) U d d m
    Γ ⊢[PRAAx] matEq (matMul R (transpose R d (d+m)) d (d+m) d)
      (scaleMat (natCode (succ s)) (identityMat d) d d) d d := by
  intro R
  refine matEq_trans (matMul_congr_right R d (d+m) d (transpose_hcatMat _ _ _ _ _)) ?_
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ _ _ _ _) ?_
  have h := matEq_trans (matMul_id_left (Γ := Γ) (transpose (identityMat d) d d) d d)
    (transpose_identityMat d)
  exact matEq_trans (matAdd_congr_matEq h hu) (matEq_trans (matAdd_comm _ _ _ _) (scale_succ _ _ _ _))

theorem projector (hs : Γ ⊢[PRAAx] le one s)
    (hu : Γ ⊢[PRAAx] matEq (matMul U (transpose U d m) d m d)
      (scaleMat (natCode s) (identityMat d) d d) d d)
    (hx : Γ ⊢[PRAAx] matEq (scaleMat (natCode (succ s))
      (matMul (transpose X d m) X m d m) m m) (matMul (transpose U d m) U m d m) m m) :
    let F := frame U X d m s
    let R := hcatMat (identityMat d) U d d m
    Γ ⊢[PRAAx] matEq (matMul F (transpose F (d+m) m) (d+m) m (d+m))
      (matSub (identityMat (d+m)) (scaleMat (reciprocal (natCode (succ s)))
        (matMul (transpose R d (d+m)) R (d+m) d (d+m)) (d+m) (d+m)) (d+m) (d+m)) (d+m) (d+m) := by
  have h := centered_gram hs hu hx
  exact complement (.eqRefl _) (Common.one_le_succ _) (full_row hu) h.andE₁ h.andE₂

#print axioms complement
#print axioms full_row
#print axioms projector

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
