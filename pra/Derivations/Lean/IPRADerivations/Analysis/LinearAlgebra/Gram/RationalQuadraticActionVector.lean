import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticGridReader

/-! # Rational matrix and vector actions of a quadratic array

Expanding an array gives a rational table of two-by-two blocks. The
first column in each block column is the interleaved vector of the
corresponding quadratic column. This allows a rational operator to act
on a single quadratic vector without hypotheses on any other vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (args subst_args)
open LeanProofs.IPRA.Foundations
open BackwardViability (bit_of_lt_two)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalBlockSchur (blk blk_at)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalIntegerNormalization (normalize)
open RationalKroneckerProduct (kron_quo_lt)
open RationalLocalDefect (matMul_subMat_cols)
open RationalMatrixAlgebra
open RationalSignedInteger (normalize_one_congr)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat colOfMat_at)
open RationalTwoByTwo (low high at00 at10)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : QBody} {a b : ZT n}
variable {A M N K r c i j x : PTm n}

private def actionBlock (P : QBody) (a b : ZT n) (x i j : PTm n) :=
  normAction a b (P.cell i j x)

ipra_subst actionBlock [subst_normAction,QBody.cell,QBody.val,ZB.subst_val,subst_pairT]

def expandedCell (P : QBody) (a b : ZT n) (x i j : PTm n) :=
  cell (normAction a b (P.cell (quo i two) (quo j two) x)) (rem i two) (rem j two)

ipra_subst expandedCell [subst_cell,subst_normAction,QBody.cell,QBody.val,ZB.subst_val,
  subst_pairT,quo,rem,subst_ap2]

private def expansion (P : QBody) : PTm 3 :=
  Syn.subst (Matrix.vecCons (var 0) (Matrix.vecCons (var 1) (pairVectorField 4 (var 2))))
    (expandedCell P ⟨var 2,var 3⟩ ⟨var 4,var 5⟩ (var 6) (var 0) (var 1) : PTm 7)

def actionMatrix (P : QBody) (a b : ZT n) (M N x : PTm n) :=
  Table.table (expansion P) (M*two) (N*two) (args a b x)

ipra_subst actionMatrix [Table.subst_table,subst_args]

theorem action_matrix_cell (P : QBody) (a b : ZT n) (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (M*two)) (hj : Γ ⊢[PRAAx] lt j (N*two)) :
    Γ ⊢[PRAAx] cell (actionMatrix P a b M N x) i j ≐ expandedCell P a b x i j := by
  have e := toPR_pairVector3_eq (Γ := Γ) (k := 4)
    (expandedCell P ⟨var 2,var 3⟩ ⟨var 4,var 5⟩ (var 6) (var 0) (var 1)) i j
    ![a.pos,a.neg,b.pos,b.neg,x]
  refine (Table.table_lookup (expansion P) _ _ _ _ _ hi hj).eqTrans
    ((toPR_eq (expansion P) ![i,j,args a b x]).eqSymm.eqTrans (e.eqTrans ?_))
  rw [subst_expandedCell]
  exact .eqRefl _

private theorem action_matrix_entry (P : QBody) (a b : ZT n) (x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r M) (hc : Γ ⊢[PRAAx] lt c N)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell (blk (actionMatrix P a b M N x) r c two) i j ≐
      cell (normAction a b (P.cell r c x)) i j := by
  refine (blk_at _ _ _ _ _ _ hi hj).eqTrans ((action_matrix_cell P a b x
    (Order.mul_add_lt_mul hr hi) (Order.mul_add_lt_mul hc hj)).eqTrans ?_)
  have d := BlockSum.qr_block (i := r) Common.two_pos hi
  have f := BlockSum.qr_block (i := c) Common.two_pos hj
  refine cell_congr ?_ d.andE₂ f.andE₂
  change Γ ⊢[PRAAx] actionBlock P a b x (quo (r*two+i) two) (quo (c*two+j) two) ≐ actionBlock P a b x r c
  ipra_rw [d.andE₁,f.andE₁] using [subst_actionBlock]

theorem action_matrix_grid (P : QBody) (a b : ZT n) (M N x : PTm n) :
    Γ ⊢[PRAAx] actionGrid P a b (actionMatrix P a b M N x) x M N := by
  unfold actionGrid actionRow
  ipra_enter [hr,hc] using [subst_actionEntry,subst_actionMatrix]
  unfold actionEntry
  exact RationalTwoByTwo.of_entries (action_matrix_entry P _ _ _ hr hc low low)
    (action_matrix_entry P _ _ _ hr hc low high) (action_matrix_entry P _ _ _ hr hc high low)
    (action_matrix_entry P _ _ _ hr hc high high)

theorem pair_of_action {v : QT n}
    (h : Γ ⊢[PRAAx] matEq (blk A r c two) (normAction a b v) two two)
    (hr : Γ ⊢[PRAAx] lt r M) :
    Γ ⊢[PRAAx] rationalEq (cell (colOfMat A (c*two) (M*two)) (r*two) zero) (normalize v.re one) ⋏
      rationalEq (cell (colOfMat A (c*two) (M*two)) (r*two+one) zero) (normalize v.im one) := by
  have l := (blk_at A r c two zero zero low low).eqTrans
    ((cell_congr (.eqRefl _) (add_zero _) (add_zero _)).eqTrans
      (colOfMat_at A _ _ _ (Order.mul_lt_mul_right Common.one_le_two hr)).eqSymm)
  have u := (blk_at A r c two one zero high low).eqTrans
    ((cell_congr (.eqRefl _) (.eqRefl _) (add_zero _)).eqTrans
      (colOfMat_at A _ _ _ (Order.mul_add_lt_mul hr high)).eqSymm)
  exact .andI (rationalEq_congr l (at00 _ _ _ _) (matEq_at h low low))
    (rationalEq_congr u (at10 _ _ _ _) (matEq_at h high low))

theorem column_of_action (h : Γ ⊢[PRAAx] actionGrid P.transpose a b A x M N)
    (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] matEq (colOfMat A (c*two) (M*two)) (P.rowVector M x c) (M*two) one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h,hc] using [subst_actionGrid,subst_rationalEq,subst_cell,
    subst_colOfMat,QBody.subst_rowVector]
  ipra_scope [u,z] sh Δ shifting [M,x,c]
  have hr := kron_quo_lt hi
  have p := pair_of_action (action_at h hr hc) hr
  have e := P.transpose_at c' (quo u two) x' (Γ := Δ)
  have w := P.row_vector_at M' x' c' _ hr
  ipra_rw [Order.eq_zero_of_lt_one hj,BlockCoordinates.coordinate u two Common.one_le_two]
    using [subst_rationalEq,subst_cell]
  ipra_rcases bit_of_lt_two (div_mod_at (x := u) Common.two_pos).andE₂ as l | r with [p,e,w]
  · ipra_rw [l,add_zero] using [subst_rationalEq,subst_cell]
    exact rationalEq_congr (.eqRefl _) ((normalize_one_congr e.andE₁).eqTrans w.andE₁.eqSymm) p.andE₁
  · ipra_rw [r] using [subst_rationalEq,subst_cell]
    exact rationalEq_congr (.eqRefl _) ((normalize_one_congr e.andE₂).eqTrans w.andE₂.eqSymm) p.andE₂

/-- Apply the rational realization of P to row s of Q as a column. -/
theorem action_vector_at (Q : QBody) (s y : PTm n)
    (h : Γ ⊢[PRAAx] actionGrid P a b A x M K) (hr : Γ ⊢[PRAAx] lt r M) :
    let D := matMul A (Q.rowVector K y s) (M*two) (K*two) one
    let v := P.product Q.transpose a b K r s x y
    Γ ⊢[PRAAx] rationalEq (cell D (r*two) zero) (normalize v.re one) ⋏
      rationalEq (cell D (r*two+one) zero) (normalize v.im one) := by
  dsimp only
  have hs : Γ ⊢[PRAAx] lt s (succ s) := le_refl _
  have g := action_matrix_grid (Γ := Γ) Q.transpose a b K (succ s) y
  have bound := le_congr (succ_eq_add_one (s*two)) (.eqRefl _)
    (Order.mul_lt_mul_right Common.one_le_two hs)
  have d := matEq_trans (matMul_congr_right A (M*two) (K*two) one (matEq_symm (column_of_action g hs)))
    (matMul_subMat_cols _ _ _ _ _ _ _ bound)
  have p := pair_of_action (normAction_product_at h g hr hs) hr
  exact .andI
    (rationalEq_trans (matEq_at d (Order.mul_lt_mul_right Common.one_le_two hr) (le_refl one)) p.andE₁)
    (rationalEq_trans (matEq_at d (Order.mul_add_lt_mul hr high) (le_refl one)) p.andE₂)

/-- Identify a whole block from the image of one coefficient vector. -/
theorem action_of_image {D t : PTm n} (Q : QBody) (s y : PTm n)
    (grid : Γ ⊢[PRAAx] actionGrid P (-ZT.ofNat t) (ZT.ofNat one) A x M K)
    (h : Γ ⊢[PRAAx] respectsCompanion D t M N)
    (hr : Γ ⊢[PRAAx] lt r M) (hc : Γ ⊢[PRAAx] lt c N)
    (col : Γ ⊢[PRAAx] matEq (colOfMat D (c*two) (M*two))
      (matMul A (Q.rowVector K y s) (M*two) (K*two) one) (M*two) one) :
    let u := -ZT.ofNat t
    let v := ZT.ofNat (one : PTm n)
    Γ ⊢[PRAAx] matEq (blk D r c two)
      (normAction u v (P.product Q.transpose u v K r s x y)) two two := by
  dsimp only
  have p := action_vector_at Q s y grid hr
  exact action_of_pair _ h hr hc
    (rationalEq_trans (rationalEq_congr (colOfMat_at _ _ _ _ (Order.mul_lt_mul_right Common.one_le_two hr))
      (.eqRefl _) (matEq_at col (Order.mul_lt_mul_right Common.one_le_two hr) (le_refl one))) p.andE₁)
    (rationalEq_trans (rationalEq_congr (colOfMat_at _ _ _ _ (Order.mul_add_lt_mul hr high))
      (.eqRefl _) (matEq_at col (Order.mul_add_lt_mul hr high) (le_refl one))) p.andE₂)

#print axioms action_of_image
#print axioms action_matrix_cell
#print axioms action_matrix_grid
#print axioms pair_of_action
#print axioms column_of_action
#print axioms action_vector_at

end LeanProofs.IPRA.Analysis.RationalQuadratic
