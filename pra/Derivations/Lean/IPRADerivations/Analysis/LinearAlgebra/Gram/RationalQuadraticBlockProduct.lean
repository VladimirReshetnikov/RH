import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Rational block representation of rectangular quadratic products

The blocks use consecutive pairs of rows and columns. The inner length
may be zero. A change of representation of any rational entries is
harmless, since the comparison uses matrix equality throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalSyntheticDivision (qadd_congr)
open RationalArgmin (subst_rationalEq)
open RationalBlockSchur (blk subst_blk blkMulBody blkMulData subst_blkMulData blkMulBody_at blk_matMul_cell)
open RationalBlockTriangular (matAdd_at zeroMat_at)
open RationalGaussianEmbedding (embed subst_embed embed_zero embed_eq_iff embed_add embed_congr)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def actionSum (f : QBody) (a b : ZT n) (N x : PTm n) :=
  normAction a b (f.sum N x)

ipra_subst actionSum [subst_normAction,QBody.sum,ZB.subst_sum]

private theorem base (f : QBody) (a b : ZT n) (x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] embed (cell (actionSum f a b zero x) i j) ≐ GaussianRationalHorner.qzero := by
  have e : Γ ⊢[PRAAx] QT.eqFm (f.sum zero x) QT.zero := by
    apply Prf.andI <;> apply ZT.derive <;> simp [QBody.sum,QT.zero,ZB.toZ_sum_zero]
  have z := matEq_trans (matEq_of_eq (normAction_congr a b e)) (normAction_zero a b)
  exact ((embed_eq_iff _ _).iffMpr (matEq_at z hi hj)).eqTrans
    ((embed_congr (zeroMat_at _ _ _ _ hi hj)).eqTrans embed_zero)

private theorem advance (f : QBody) (a b : ZT n) (N x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] embed (cell (actionSum f a b (succ N) x) i j) ≐
      GaussianRationalHorner.qadd (embed (cell (actionSum f a b N x) i j))
        (embed (cell (normAction a b (f.val N x)) i j)) := by
  have e : Γ ⊢[PRAAx] QT.eqFm (f.sum (succ N) x) (QT.add (f.sum N x) (f.val N x)) := by
    apply Prf.andI <;> apply ZT.derive <;> simp [QBody.sum,QBody.val,QT.add,ZB.toZ_sum_succ]
  have z := matEq_trans (matEq_of_eq (normAction_congr a b e))
    (matEq_symm (normAction_add a b (f.sum N x) (f.val N x)))
  exact ((embed_eq_iff _ _).iffMpr (matEq_at z hi hj)).eqTrans
    ((embed_congr (matAdd_at _ _ _ _ _ _ hi hj)).eqTrans (embed_add _ _))

/-- Each coordinate of the action commutes with a bounded sum. -/
theorem action_sum (f : QBody) (a b : ZT n) (T : PTm 2) (N x y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 T (var 0) (Syn.shift y) ≐ embed (cell
        (normAction (liftZ a) (liftZ b) (f.val (var 0) (Syn.shift x))) (Syn.shift i) (Syn.shift j)))) :
    Γ ⊢[PRAAx] sum T N y ≐ embed (cell (actionSum f a b N x) i j) := by
  ipra_binduct_upto N using [subst_sum,subst_embed,subst_cell,subst_actionSum]
  · exact (GaussianRationalFiniteSum.sum_zero T y).eqTrans (base f a b x i j hi hj).eqSymm
  · ipra_step [ih,hk] with [hi,hj] using [subst_sum,subst_embed,subst_cell,subst_actionSum]
    exact (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
      ((qadd_congr ih (h.allOpen.wk2.impE hk)).eqTrans
        (advance f (liftZ a) (liftZ b) (var 0) (Syn.shift x) _ _ hi hj).eqSymm)

def actionEntry (P : QBody) (a b : ZT n) (A x i j : PTm n) :=
  matEq (blk A i j two) (normAction a b (P.cell i j x)) two two

def actionRow (P : QBody) (a b : ZT n) (A x N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    actionEntry P (liftZ a) (liftZ b) (Syn.shift A) (Syn.shift x) (Syn.shift i) (var 0))

def actionGrid (P : QBody) (a b : ZT n) (A x M N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    actionRow P (liftZ a) (liftZ b) (Syn.shift A) (Syn.shift x) (Syn.shift N) (var 0))

ipra_subst actionEntry [subst_matEq,subst_blk,subst_normAction,QBody.cell,QBody.val,ZB.subst_val,subst_pairT]
ipra_subst actionRow [subst_actionEntry,liftZ,ZT.subst_up_shift]
ipra_subst actionGrid [subst_actionRow,liftZ,ZT.subst_up_shift]

variable {P Q : QBody} {a b : ZT n} {A B x y M N K r c : PTm n}

theorem action_at (g : Γ ⊢[PRAAx] actionGrid P a b A x M N)
    (hr : Γ ⊢[PRAAx] lt r M) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] matEq (blk A r c two) (normAction a b (P.cell r c x)) two two := by
  change Γ ⊢[PRAAx] actionEntry P a b A x r c
  ipra_elim g at r with [hr] using [actionGrid,subst_actionRow,liftZ,ZT.subst_inst_shift]
    at c with [hc] using [actionRow,subst_actionEntry,liftZ,ZT.subst_inst_shift]

private theorem product_cell {i j : PTm n}
    (left : Γ ⊢[PRAAx] actionGrid P a b A x M K)
    (right : Γ ⊢[PRAAx] actionGrid Q a b B y K N)
    (hr : Γ ⊢[PRAAx] lt r M) (hc : Γ ⊢[PRAAx] lt c N)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] embed (cell (blk (matMul A B (M*two) (K*two) (N*two)) r c two) i j) ≐
      embed (cell (normAction a b (P.product Q a b K r c x y)) i j) := by
  refine (blk_matMul_cell A B _ _ _ _ _ _ _ _ hr hc hi hj).eqTrans
    (action_sum (P.terms Q) a b blkMulBody K (QBody.termArgs a b r c x y) _ _ _ hi hj ?_)
  ipra_enter [hk] with [left,right,hr,hc,hi,hj] using
    [subst_actionGrid,subst_blkMulData,QBody.termArgs,subst_args,subst_pairT]
  ipra_scope k sh Δ shifting [A,B,r,c,x,y,i,j]
  refine (blkMulBody_at A' B' r' c' two i' j' k).eqTrans ((embed_eq_iff _ _).iffMpr
    (matEq_at (matEq_trans (matEq_matMul (action_at left hr hk) (action_at right hk hc))
      (matEq_trans (normAction_mul _ _ _ _) (matEq_of_eq ?_))) hi hj))
  exact (normAction_congr (liftZ a) (liftZ b)
    (QBody.terms_at P Q (liftZ a) (liftZ b) r' c' x' y' k)).eqSymm

theorem normAction_product_at (left : Γ ⊢[PRAAx] actionGrid P a b A x M K)
    (right : Γ ⊢[PRAAx] actionGrid Q a b B y K N)
    (hr : Γ ⊢[PRAAx] lt r M) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] matEq (blk (matMul A B (M*two) (K*two) (N*two)) r c two)
      (normAction a b (P.product Q a b K r c x y)) two two := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [left,right,hr,hc] using [subst_actionGrid,subst_rationalEq,
    subst_cell,subst_blk,subst_matMul,subst_normAction,QBody.product,QBody.sum,ZB.subst_sum,
    QBody.termArgs,subst_args,subst_pairT]
  exact (embed_eq_iff _ _).iffMp (product_cell left right hr hc hi hj)

theorem action_mul (left : Γ ⊢[PRAAx] actionGrid P a b A x M K)
    (right : Γ ⊢[PRAAx] actionGrid Q a b B y K N) :
    Γ ⊢[PRAAx] actionGrid (P.mul Q) a b (matMul A B (M*two) (K*two) (N*two))
      (QBody.mulArgs a b K x y) M N := by
  unfold actionGrid actionRow
  ipra_enter [hr,hc] with [left,right] using
    [subst_actionGrid,subst_actionEntry,subst_matMul,QBody.mulArgs,subst_args,subst_pairT]
  unfold actionEntry
  exact matEq_trans (normAction_product_at left right hr hc)
    (matEq_of_eq (normAction_congr _ _ (QBody.mul_at P Q _ _ _ _ _ _ _)).eqSymm)

theorem action_reflect {u v : ZT n} (left : Γ ⊢[PRAAx] actionGrid P a b A x M N)
    (right : Γ ⊢[PRAAx] actionGrid Q u v B y M N)
    (e : Γ ⊢[PRAAx] matEq A B (M*two) (N*two)) :
    Γ ⊢[PRAAx] QBody.agrees P Q M N x y := by
  unfold QBody.agrees QBody.agreesRow
  ipra_enter [hr,hc] with [left,right,e] using
    [subst_actionGrid,subst_matEq,QBody.subst_agreesEntry]
  unfold QBody.agreesEntry
  exact normAction_reflect (matEq_trans (matEq_symm (action_at left hr hc))
    (matEq_trans (RationalBlockSchur.blk_congr_matEq e hr hc) (action_at right hr hc)))

theorem action_agrees (left : Γ ⊢[PRAAx] actionGrid P a b A x M N)
    (right : Γ ⊢[PRAAx] actionGrid Q a b B y M N)
    (e : Γ ⊢[PRAAx] QBody.agrees P Q M N x y) :
    Γ ⊢[PRAAx] matEq A B (M*two) (N*two) := by
  apply RationalBlockSchur.matEq_of_blk
  ipra_enter [hr,hc] with [left,right,e] using [subst_actionGrid,QBody.subst_agrees]
  exact matEq_trans (action_at left hr hc)
    (matEq_trans (matEq_of_eq (normAction_congr _ _ (QBody.agrees_at P Q _ _ _ _ _ _ e hr hc)))
      (matEq_symm (action_at right hr hc)))

#print axioms action_reflect
#print axioms action_agrees
#print axioms action_sum
#print axioms action_at
#print axioms normAction_product_at
#print axioms action_mul

end LeanProofs.IPRA.Analysis.RationalQuadratic
