import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCenteredDenominator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerAssociation

/-! # Tensor products and compositions of isometries with a common denominator -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_identity
  integer_rect_of_matEq integer_kron)
open RationalKroneckerProduct (matKron subst_matKron matKron_id matMul_matKron transpose_matKron
  matKron_scale_left matKron_scale_right matKron_congr_matEq)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq wellFormedRect_scaleMat)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalBlockTriangular (transpose_identityMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y U V F G a b d e m k r s : PTm n}

def certified (X G m k a : PTm n) :=
  matEq (matMul (transpose X m k) X k m k) (identityMat k) k k ⋏
  matEq (matMul X (transpose X m k) m k m) G m m ⋏
  integerRect (scaleMat (natCode a) X m k) m k

ipra_subst certified [subst_matEq,subst_transpose,subst_matMul,subst_identityMat,
  subst_integerRect,subst_scaleMat,subst_natCode]

theorem change_kernel (h : Γ ⊢[PRAAx] certified X F m k a)
    (e : Γ ⊢[PRAAx] matEq F G m m) :
    Γ ⊢[PRAAx] certified X G m k a :=
  .andI h.andE₁ (.andI (matEq_trans h.andE₂.andE₁ e) h.andE₂.andE₂)

theorem tensor_columns (x : Γ ⊢[PRAAx] matEq (matMul (transpose A m k) A k m k) X k k)
    (y : Γ ⊢[PRAAx] matEq (matMul (transpose B r s) B s r s) Y s s) :
    let C := matKron A B m k r s
    Γ ⊢[PRAAx] matEq (matMul (transpose C (m*r) (k*s)) C (k*s) (m*r) (k*s))
      (matKron X Y k k s s) (k*s) (k*s) :=
  matEq_trans (matMul_congr_left _ _ _ _ (transpose_matKron _ _ _ _ _ _))
    (matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _) (matKron_congr_matEq x y))

theorem tensor_rows (x : Γ ⊢[PRAAx] matEq (matMul A (transpose A m k) m k m) X m m)
    (y : Γ ⊢[PRAAx] matEq (matMul B (transpose B r s) r s r) Y r r) :
    let C := matKron A B m k r s
    Γ ⊢[PRAAx] matEq (matMul C (transpose C (m*r) (k*s)) (m*r) (k*s) (m*r))
      (matKron X Y m m r r) (m*r) (m*r) :=
  matEq_trans (matMul_congr_right _ _ _ _ (transpose_matKron _ _ _ _ _ _))
    (matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _) (matKron_congr_matEq x y))

theorem tensor_integer_left (x : Γ ⊢[PRAAx] integerRect A m k)
    (y : Γ ⊢[PRAAx] integerRect (scaleMat (natCode b) B r s) r s) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode b) (matKron A B m k r s) (m*r) (k*s)) (m*r) (k*s) :=
  integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) (matEq_symm (matKron_scale_right _ _ _ _ _ _ _))
    (integer_kron x y)

theorem tensor_integer_right (x : Γ ⊢[PRAAx] integerRect (scaleMat (natCode a) A m k) m k)
    (y : Γ ⊢[PRAAx] integerRect B r s) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode a) (matKron A B m k r s) (m*r) (k*s)) (m*r) (k*s) :=
  integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) (matEq_symm (matKron_scale_left _ _ _ _ _ _ _))
    (integer_kron x y)

theorem id_columns (r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (identityMat r) r r) (identityMat r) r r r)
      (identityMat r) r r :=
  matEq_trans (matMul_id_right _ _ _) (transpose_identityMat r)

theorem id_rows (r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (identityMat r) (transpose (identityMat r) r r) r r r)
      (identityMat r) r r :=
  matEq_trans (matMul_id_left _ _ _) (transpose_identityMat r)

theorem tensor_left (r : PTm n) (h : Γ ⊢[PRAAx] certified X F m k a) :
    Γ ⊢[PRAAx] certified (matKron (identityMat r) X r r m k)
      (matKron (identityMat r) F r r m m) (r*m) (r*k) a :=
  .andI (matEq_trans (tensor_columns (id_columns _) h.andE₁) (matKron_id _ _))
    (.andI (tensor_rows (id_rows _) h.andE₂.andE₁)
      (tensor_integer_left (integer_identity _) h.andE₂.andE₂))

theorem tensor_right (r : PTm n) (h : Γ ⊢[PRAAx] certified X F m k a) :
    Γ ⊢[PRAAx] certified (matKron X (identityMat r) m k r r)
      (matKron F (identityMat r) m m r r) (m*r) (k*r) a :=
  .andI (matEq_trans (tensor_columns h.andE₁ (id_columns _)) (matKron_id _ _))
    (.andI (tensor_rows h.andE₂.andE₁ (id_rows _))
      (tensor_integer_right h.andE₂.andE₂ (integer_identity _)))

theorem product_columns (e : Γ ⊢[PRAAx] matEq (matMul (transpose X m k) X k m k) A k k)
    (Y r : PTm n) :
    let C := matMul X Y m k r
    Γ ⊢[PRAAx] matEq (matMul (transpose C m r) C r m r)
      (matMul (transpose Y k r) (matMul A Y k k r) r k r) r r := by
  intro C
  refine matEq_trans (matMul_congr_left _ _ _ _ (transpose_matMul _ _ _ _ _)) ?_
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ _ _ _ ?_)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left _ _ _ _ e)

theorem product_rows (X m : PTm n)
    (e : Γ ⊢[PRAAx] matEq (matMul Y (transpose Y k r) k r k) A k k) :
    let C := matMul X Y m k r
    Γ ⊢[PRAAx] matEq (matMul C (transpose C m r) m r m)
      (matMul (matMul X A m k k) (transpose X m k) m k m) m m := by
  intro C
  refine matEq_trans (matMul_congr_right _ _ _ _ (transpose_matMul _ _ _ _ _)) ?_
  refine matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left _ _ _ _ ?_)
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ _ _ _ e)

theorem product_integer (x : Γ ⊢[PRAAx] integerRect (scaleMat (natCode a) X m k) m k)
    (y : Γ ⊢[PRAAx] integerRect (scaleMat (natCode b) Y k r) k r) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode (a*b)) (matMul X Y m k r) m r) m r := by
  refine integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) (matEq_trans (scale_product _ _ _ _ _)
    (matEq_symm ?_)) (integer_mul x y)
  exact matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left _ _ _ _ _ _))

theorem compose (x : Γ ⊢[PRAAx] certified X F m k a) (y : Γ ⊢[PRAAx] certified Y G k r b) :
    Γ ⊢[PRAAx] certified (matMul X Y m k r)
      (matMul (matMul X G m k k) (transpose X m k) m k m) m r (a*b) :=
  .andI (matEq_trans (product_columns x.andE₁ Y r)
    (matEq_trans (matMul_congr_right _ _ _ _ (matMul_id_left _ _ _)) y.andE₁))
    (.andI (product_rows _ _ y.andE₂.andE₁) (product_integer x.andE₂.andE₂ y.andE₂.andE₂))

#print axioms tensor_left
#print axioms tensor_right
#print axioms compose

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
