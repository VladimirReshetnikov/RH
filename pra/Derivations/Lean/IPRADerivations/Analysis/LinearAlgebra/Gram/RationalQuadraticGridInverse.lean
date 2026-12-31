import IPRADerivations.Algebra.QuadraticGramInverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticScalarGrid
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalProduct

/-! # Reading a scaled inverse from rational quadratic blocks

A rational product equal to a signed scalar identity gives exact
quadratic coefficient equalities. Only the last step reduces them
modulo K, so the scalar need not be invertible modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open LeanProofs.IPRA.QBody (selector inverseRows basisRow congr_of_eq)
open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (multiply_congr)
open RationalBlockSchur (blk blk_congr_matEq blk_matKron)
open RationalBorderScale (border)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalKroneckerProduct (matKron matKron_scale_left matKron_id)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq)
open RationalSignedInteger (natCode natCode_congr normalize_one_congr normalize_one_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q : QBody}
variable {a b e : ZT n} {X Y M N x y K i j c : PTm n}

theorem scaled_identity_block (a b e : ZT n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] matEq
      (blk (scaleMat (normalize e one) (identityMat (M*two)) (M*two) (M*two)) i j two)
      (normAction a b (selector e i j)) two two := by
  let s := normalize e one
  let A := scaleMat s (identityMat M) M M
  have lift := matEq_trans (matKron_scale_left s (identityMat M) (identityMat two) M M two two)
    (scaleMat_congr_matEq (rationalEq_refl s) (matKron_id M two) (Γ := Γ))
  have scalar : Γ ⊢[PRAAx] cell A i j ≐ normalize (e * ZT.ofNat (eqb j i)) one :=
    (scaleMat_at s _ _ _ _ _ hi hj).eqTrans
      ((multiply_congr (.eqRefl _) ((identityMat_eqb hi hj).eqTrans (natCode_congr (eqb_comm i j)))).eqTrans
        (normalize_one_mul e (ZT.ofNat (eqb j i))))
  exact ipra_chain matEq_trans [
    matEq_symm (blk_congr_matEq lift hi hj),
    blk_matKron A (identityMat two) M M two i j hi hj,
    scaleMat_congr_matEq (rationalEq_of_eq scalar) (matEq_refl (identityMat two) two two),
    scalar_normAction a b _]

theorem product_eq_selector (left : Γ ⊢[PRAAx] actionGrid P a b X x M N)
    (right : Γ ⊢[PRAAx] actionGrid Q a b Y y N M)
    (mul : Γ ⊢[PRAAx] matEq (matMul X Y (M*two) (N*two) (M*two))
      (scaleMat (normalize e one) (identityMat (M*two)) (M*two) (M*two)) (M*two) (M*two))
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] QT.eqFm (P.product Q a b N i j x y) (selector e i j) :=
  normAction_reflect (matEq_trans (matEq_symm (normAction_product_at left right hi hj))
    (matEq_trans (blk_congr_matEq mul hi hj) (scaled_identity_block a b e hi hj)))

theorem inverse_rows_of_grid (hk : Γ ⊢[PRAAx] le one K)
    (left : Γ ⊢[PRAAx] actionGrid P a b X x M M)
    (right : Γ ⊢[PRAAx] actionGrid Q a b Y y M M)
    (mul : Γ ⊢[PRAAx] matEq (matMul X Y (M*two) (M*two) (M*two))
      (scaleMat (normalize e one) (identityMat (M*two)) (M*two) (M*two)) (M*two) (M*two)) :
    Γ ⊢[PRAAx] inverseRows P Q a b e K M x y := by
  unfold inverseRows basisRow
  ipra_enter [hi,hj] with [hk,left,right,mul] using [subst_actionGrid,subst_matEq,
    subst_matMul,subst_scaleMat,subst_identityMat,subst_normalize]
  exact congr_of_eq hk (product_eq_selector left right mul hi hj)

theorem inverse_rows_of_square (hk : Γ ⊢[PRAAx] le one K)
    (left : Γ ⊢[PRAAx] actionGrid P a b X x M M)
    (right : Γ ⊢[PRAAx] actionGrid Q a b Y y M M)
    (mul : Γ ⊢[PRAAx] matEq (matMul X Y (M*two) (M*two) (M*two))
      (border (c*c) (M*two)) (M*two) (M*two)) :
    Γ ⊢[PRAAx] inverseRows P Q a b (ZT.ofNat c * ZT.ofNat c) K M x y := by
  have sq : Γ ⊢[PRAAx] natCode (c*c) ≐ normalize (ZT.ofNat c * ZT.ofNat c) one :=
    normalize_one_congr (a := ZT.ofNat (c*c)) (by ipra_lc)
  exact inverse_rows_of_grid hk left right
    (matEq_trans mul (scaleMat_congr_matEq (rationalEq_of_eq sq) (matEq_refl _ _ _)))

#print axioms scaled_identity_block
#print axioms product_eq_selector
#print axioms inverse_rows_of_grid
#print axioms inverse_rows_of_square

end LeanProofs.IPRA.Analysis.RationalQuadratic
