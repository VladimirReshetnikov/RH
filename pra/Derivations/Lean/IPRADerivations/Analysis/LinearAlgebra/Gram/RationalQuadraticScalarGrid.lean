import IPRADerivations.Algebra.QuadraticIntegerColumn
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticBlockProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuadraticProjection

/-! # Scalar matrices in a quadratic order

If the coefficient of ω vanishes in every entry, a rectangular
matrix over the quadratic order acts by the Kronecker product of
its scalar matrix with the two-dimensional identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalBlockSchur (blk_matKron blk_congr_matEq)
open RationalDivision (rationalEq_symm)
open RationalIntegerNormalization (normalize)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_at scaleMat_congr_matEq)
open RationalSignedInteger (normalize_one_mul normalize_one_congr)
open RationalTwoByTwo

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N r c : PTm n}

theorem scalar_normAction (a b z : ZT n) :
    Γ ⊢[PRAAx] matEq (scaleMat (normalize z one) (identityMat two) two two)
      (normAction a b ⟨z,ZT.ofNat zero⟩) two two := by
  have atIndex {i j t : PTm n} (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
      (h : Γ ⊢[PRAAx] cell (identityMat two) i j ≐ normalize (ZT.ofNat t) one) :
      Γ ⊢[PRAAx] cell (scaleMat (normalize z one) (identityMat two) two two) i j ≐
        normalize (z*ZT.ofNat t) one :=
    (scaleMat_at _ _ _ _ _ _ hi hj).eqTrans
      ((multiply_congr (.eqRefl _) h).eqTrans (normalize_one_mul _ _))
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  unfold normAction
  refine of_entries
    ((atIndex (t := one) low low (identityMat_diag _ _ _ low low (.eqRefl _))).eqTrans
      (Prf.eqTrans (normalize_one_congr ?_) (at00 _ _ _ _).eqSymm))
    ((atIndex (t := zero) low high (identityMat_off _ _ _ low high ne)).eqTrans
      (Prf.eqTrans (normalize_one_congr ?_) (at01 _ _ _ _).eqSymm))
    ((atIndex (t := zero) high low (identityMat_off _ _ _ high low (Order.ne_symm ne))).eqTrans
      (Prf.eqTrans (normalize_one_congr ?_) (at10 _ _ _ _).eqSymm))
    ((atIndex (t := one) high high (identityMat_diag _ _ _ high high (.eqRefl _))).eqTrans
      (Prf.eqTrans (normalize_one_congr ?_) (at11 _ _ _ _).eqSymm))
  all_goals ipra_lc

/-- A single scalar block. The ambient matrix may use any rational representatives. -/
theorem scalar_action_at (P : QBody) (a b : ZT n) (A x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r M) (hc : Γ ⊢[PRAAx] lt c N)
    (re : Γ ⊢[PRAAx] rationalEq (normalize (P.cell r c x).re one) (cell A r c))
    (im : Γ ⊢[PRAAx] ZT.eq (P.cell r c x).im (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] actionEntry P a b (matKron A (identityMat two) M N two two) x r c := by
  let v := P.cell r c x
  have eq : Γ ⊢[PRAAx] QT.eqFm v ⟨v.re,ZT.ofNat zero⟩ := .andI (ZT.eq_refl _) im
  unfold actionEntry
  exact ipra_chain matEq_trans [
    blk_matKron A (identityMat two) M N two r c hr hc,
    scaleMat_congr_matEq (rationalEq_symm re) (matEq_refl (identityMat two) two two),
    scalar_normAction a b v.re, matEq_of_eq (normAction_congr a b eq).eqSymm]

theorem scalar_action_grid (P : QBody) (a b : ZT n) {A x : PTm n}
    (re : Γ ⊢[PRAAx] matEq (projection P M N x) A M N)
    (im : Γ ⊢[PRAAx] QBody.agrees P (QBody.integerMatrix P.re) M N x x) :
    Γ ⊢[PRAAx] actionGrid P a b (matKron A (identityMat two) M N two two) x M N := by
  unfold actionGrid actionRow
  ipra_enter [hr,hc] with [re,im] using [subst_actionEntry,subst_matKron,subst_identityMat,
    subst_matEq,subst_projection,QBody.subst_agrees]
  refine scalar_action_at P _ _ _ _ hr hc
    (rationalEq_congr (projection_at P _ hr hc) (.eqRefl _) (matEq_at re hr hc)) ?_
  simpa only [QBody.integerMatrix,QBody.cell,QBody.val,ZB.val_zero] using
    (QBody.agrees_at _ _ _ _ _ _ _ _ im hr hc).andE₂

theorem integer_matrix_grid (R : ZB) (a b : ZT n) (M N x : PTm n) :
    let P := QBody.integerMatrix R
    Γ ⊢[PRAAx] actionGrid P a b
      (matKron (projection P M N x) (identityMat two) M N two two) x M N := by
  intro P
  refine scalar_action_grid P a b (matEq_refl _ _ _) ?_
  unfold QBody.agrees QBody.agreesRow
  ipra_enter [_hr,_hc] using [QBody.subst_agreesEntry]
  unfold QBody.agreesEntry
  exact .andI (ZT.eq_refl _) (ZT.eq_refl _)

theorem action_grid_congr {P : QBody} {a b : ZT n} {A B x : PTm n}
    (h : Γ ⊢[PRAAx] actionGrid P a b A x M N)
    (e : Γ ⊢[PRAAx] matEq A B (M*two) (N*two)) :
    Γ ⊢[PRAAx] actionGrid P a b B x M N := by
  unfold actionGrid actionRow
  ipra_enter [hr,hc] with [h,e] using [subst_actionEntry,subst_actionGrid,subst_matEq]
  unfold actionEntry
  exact matEq_trans (matEq_symm (blk_congr_matEq e hr hc)) (action_at h hr hc)

#print axioms scalar_normAction
#print axioms scalar_action_at
#print axioms scalar_action_grid
#print axioms integer_matrix_grid
#print axioms action_grid_congr

end LeanProofs.IPRA.Analysis.RationalQuadratic
