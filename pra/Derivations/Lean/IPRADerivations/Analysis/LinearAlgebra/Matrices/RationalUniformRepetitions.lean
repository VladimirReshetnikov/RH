import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalContrastPair

/-! # Uniform repetitions of an isometry

Repeat the rows R times and normalize on the right by a rational
four-squares factor. The common denominator grows by at most R. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantOrder (allOnes)
open RationalDivision (reciprocal subst_reciprocal rationalEq_refl)
open RationalDualRetraction (integer_transpose)
open RationalIndependentColumns (right_of_equal_width)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integer_kron
  integer_rect_of_matEq)
open RationalKroneckerProduct (matKron subst_matKron matKron_id matKron_scale_right matKron_scale_left)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq wellFormedRect_scaleMat)
open RationalLocalOptimalCarry (transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_scaleMat)
open RationalMetricGraph.TraceOrder (integer_ones)
open RationalNaturalScaling (divide_scale)
open RationalQuaternion (factor subst_factor factor_gram integer_factor)
open RationalRowSampling (ones subst_ones)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X G H m k R a : PTm n}

def copies (X R m k : PTm n) := matKron (transpose (ones R) one R) X R one m k

def adjust (A H R m k : PTm n) :=
  matMul A (scaleMat (reciprocal (natCode R)) H k k) m k k

def repeatBasis (X R m k u : PTm n) :=
  let H := matKron (identityMat u) (factor R) u u (num 4) (num 4)
  adjust (copies X R m k) H R (R*m) k

ipra_subst copies [subst_matKron,subst_transpose,subst_ones]
ipra_subst adjust [subst_matMul,subst_scaleMat,subst_reciprocal,subst_natCode]
ipra_subst repeatBasis [subst_adjust,subst_copies,subst_matKron,subst_identityMat,subst_factor]

theorem adjust_laws (hr : Γ ⊢[PRAAx] le one R)
    (hg : Γ ⊢[PRAAx] matEq (matMul (transpose H k k) H k k k)
      (scaleMat (natCode R) (identityMat k) k k) k k)
    (ih : Γ ⊢[PRAAx] integerRect H k k)
    (cols : Γ ⊢[PRAAx] matEq (matMul (transpose A m k) A k m k)
      (scaleMat (natCode R) (identityMat k) k k) k k)
    (rows : Γ ⊢[PRAAx] matEq (matMul A (transpose A m k) m k m) G m m)
    (ia : Γ ⊢[PRAAx] integerRect (scaleMat (natCode a) A m k) m k) :
    Γ ⊢[PRAAx] certified (adjust A H R m k) (scaleMat (reciprocal (natCode R)) G m m)
      m k (a*R) := by
  let c := reciprocal (natCode R)
  let B := scaleMat c H k k
  have inv : Γ ⊢[PRAAx] matEq (matMul (transpose B k k) H k k k) (identityMat k) k k :=
    matEq_trans (matMul_congr_left _ _ _ _ (transpose_scaleMat _ _ _ _))
      (matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
        (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) hg) (divide_scale _ _ _ _ hr)))
  have bb : Γ ⊢[PRAAx] matEq (matMul B (transpose B k k) k k k)
      (scaleMat c (identityMat k) k k) k k :=
    matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (right_of_equal_width (.eqRefl _) inv))
  have id : Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode R) (identityMat k) k k) B k k k) H k k :=
    matEq_trans (scaleMat_mul_right _ _ _ _ _ _) (matEq_trans
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ _ _)) (scale_divide H k k hr))
  refine .andI (matEq_trans (product_columns cols B k)
    (matEq_trans (matMul_congr_right _ _ _ _ id) inv)) (.andI ?_ ?_)
  · refine matEq_trans (product_rows A m bb) ?_
    have eq := matEq_trans (scaleMat_mul_left (Γ := Γ) c A (identityMat k) m k k)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right _ _ _))
    exact matEq_trans (matMul_congr_left _ _ _ _ eq)
      (matEq_trans (scaleMat_mul_right _ _ _ _ _ _) (scaleMat_congr_matEq (rationalEq_refl _) rows))
  · exact product_integer ia (integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _)
      (scale_divide _ _ _ hr) ih)

theorem repeat_laws (u : PTm n) (width : Γ ⊢[PRAAx] k ≐ u*num 4)
    (hr : Γ ⊢[PRAAx] le one R) (x : Γ ⊢[PRAAx] certified X G m k a) :
    Γ ⊢[PRAAx] certified (repeatBasis X R m k u) (matKron (average R) G R R m m)
      (R*m) k (a*R) := by
  let H := matKron (identityMat u) (factor R) u u (num 4) (num 4)
  have h : Γ ⊢[PRAAx] matEq (matMul (transpose H k k) H k k k)
      (scaleMat (natCode R) (identityMat k) k k) k k := by
    ipra_rw [width] using [subst_matEq,subst_matMul,subst_transpose,subst_scaleMat,subst_identityMat]
    exact matEq_trans (tensor_columns (id_columns _) (factor_gram R))
      (matEq_trans (matKron_scale_right _ _ _ _ _ _ _)
        (scaleMat_congr_matEq (rationalEq_refl _) (matKron_id _ _)))
  have ih : Γ ⊢[PRAAx] integerRect H k k := by
    ipra_rw [width] using [subst_integerRect]
    exact integer_kron (integer_identity _) (integer_factor _)
  have norm := matEq_trans (matMul_congr_left (Γ := Γ) (transpose (ones R) one R) one R one
    (transpose_transpose (ones R) one R)) (ones_gram R)
  have c := matEq_trans (tensor_columns norm x.andE₁)
    (matEq_trans (matKron_scale_left _ _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matKron_id _ _)))
  have r := tensor_rows (matMul_congr_right (Γ := Γ) (transpose (ones R) one R) R one R
    (transpose_transpose (ones R) one R)) x.andE₂.andE₁
  have i := tensor_integer_left (integer_transpose (integer_ones R)) x.andE₂.andE₂
  ipra_rw [one_mul k] at c using [subst_matEq,subst_matMul,subst_transpose,subst_scaleMat,subst_identityMat]
  ipra_rw [one_mul k] at r using [subst_matEq,subst_matMul,subst_transpose]
  ipra_rw [one_mul k] at i using [subst_integerRect,subst_scaleMat]
  exact change_kernel (adjust_laws hr h ih c r i) (matEq_symm (matKron_scale_left _ _ _ _ _ _ _))

#print axioms adjust_laws
#print axioms repeat_laws

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
