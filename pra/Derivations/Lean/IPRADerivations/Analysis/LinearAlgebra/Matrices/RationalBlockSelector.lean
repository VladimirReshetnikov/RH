import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Row and column selectors for matrices over a rational algebra

A rectangular submatrix cut along block boundaries still has all
blocks in the algebra. Apply this to the identity to obtain the two
coordinate selectors. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_id isBlockAlgMat_at)
open RationalBlockMatrices (subMat subst_subMat)
open RationalBlockSchur (blk subst_blk matEq_of_blk)
open RationalLocalDefect (subMat_congr_args matEq_nested_subMat
  matEq_subMat matMul_subMat_cols)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg subst_inRegAlg inRegAlg_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E uAlg u v h i j r c A B : PTm n}

def selector (v h i : PTm n) := subMat (identityMat (v*h)) zero (i*h) (v*h) h
def rowSelector (v h i : PTm n) := subMat (identityMat (v*h)) (i*h) zero h (v*h)

ipra_subst selector [subst_subMat,subst_identityMat]
ipra_subst rowSelector [subst_subMat,subst_identityMat]

theorem block_of_slice (A i j h : PTm n)
    (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (subMat A (i*h) (j*h) (u*h) (v*h)) r c h)
      (blk A (i+r) (j+c) h) h h := by
  refine matEq_trans (matEq_nested_subMat A (i*h) (j*h) (u*h) (v*h) (r*h) (c*h) h h
    (Order.mul_add_le_mul_of_lt hr) (Order.mul_add_le_mul_of_lt hc)) ?_
  exact matEq_congr (.eqRefl _) (subMat_congr_args (.eqRefl A) (by ipra_ring) (by ipra_ring)
    (.eqRefl h) (.eqRefl h)) (.eqRefl h) (.eqRefl h) (matEq_refl _ h h)

private theorem offset_lt (bound : Γ ⊢[PRAAx] le (i+r) u) (hr : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] lt (i+j) u :=
  lt_of_lt_of_le (Order.add_lt_add_left i hr) bound

theorem slice_in_field (alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A)
    (rows : Γ ⊢[PRAAx] le (i+r) u) (cols : Γ ⊢[PRAAx] le (j+c) v) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg r c h (subMat A (i*h) (j*h) (r*h) (c*h)) := by
  unfold isBlockAlgMat
  ipra_enter [hr,hc] with [alg,rows,cols] using [subst_isBlockAlgMat,subst_subMat,subst_inRegAlg,subst_blk]
  exact inRegAlg_congr_matEq (matEq_symm (block_of_slice _ _ _ _ hr hc))
    (isBlockAlgMat_at alg (offset_lt rows hr) (offset_lt cols hc))

theorem row_in_field (hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h) (hi : Γ ⊢[PRAAx] lt i v) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg one v h (rowSelector v h i) := by
  have rows : Γ ⊢[PRAAx] le (i+one) v := by ipra_le! with [hi]
  have cols := le_congr (zero_add v).eqSymm (.eqRefl _) (le_refl (Γ := Γ) v)
  have alg := slice_in_field (isBlockAlgMat_id _ _ v _ hAlg) rows cols
  ipra_rw [zero_mul h,one_mul h] at alg using [subst_isBlockAlgMat,subst_subMat]
  exact alg

theorem col_in_field (hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h) (hi : Γ ⊢[PRAAx] lt i v) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg v one h (selector v h i) := by
  have rows := le_congr (zero_add v).eqSymm (.eqRefl _) (le_refl (Γ := Γ) v)
  have cols : Γ ⊢[PRAAx] le (i+one) v := by ipra_le! with [hi]
  have alg := slice_in_field (isBlockAlgMat_id _ _ v _ hAlg) rows cols
  ipra_rw [zero_mul h,one_mul h] at alg using [subst_isBlockAlgMat,subst_subMat]
  exact alg

theorem column (A m h : PTm n) (hi : Γ ⊢[PRAAx] lt i v) :
    Γ ⊢[PRAAx] matEq (matMul A (selector v h i) m (v*h) h) (subMat A zero (i*h) m h) m h :=
  matEq_trans (matMul_subMat_cols A (identityMat (v*h)) m (v*h) (i*h) h (v*h)
    (Order.mul_add_le_mul_of_lt hi)) (matEq_subMat (le_congr (zero_add m).eqSymm (.eqRefl _) (le_refl m))
      (Order.mul_add_le_mul_of_lt hi) (matMul_id_right A m (v*h)))

theorem selected_block (A h : PTm n) (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (subMat (matMul A (selector v h c) (u*h) (v*h) h) (r*h) zero h h)
      (blk A r c h) h h := by
  have hz := le_congr (zero_add h).eqSymm (.eqRefl _) (le_refl (Γ := Γ) h)
  refine matEq_trans (matEq_subMat (Order.mul_add_le_mul_of_lt hr) hz (column A (u*h) h hc)) ?_
  refine matEq_trans (matEq_nested_subMat A zero (c*h) (u*h) h (r*h) zero h h
    (Order.mul_add_le_mul_of_lt hr) hz) ?_
  exact matEq_congr (.eqRefl _) (subMat_congr_args (.eqRefl A) (zero_add _) (add_zero _)
    (.eqRefl h) (.eqRefl h)) (.eqRefl h) (.eqRefl h) (matEq_refl _ h h)

def onSelectors (A B u v h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift v) ⟶
    matEq (matMul (Syn.shift A) (selector (Syn.shift v) (Syn.shift h) (var 0))
        (Syn.shift u*Syn.shift h) (Syn.shift v*Syn.shift h) (Syn.shift h))
      (matMul (Syn.shift B) (selector (Syn.shift v) (Syn.shift h) (var 0))
        (Syn.shift u*Syn.shift h) (Syn.shift v*Syn.shift h) (Syn.shift h))
      (Syn.shift u*Syn.shift h) (Syn.shift h))

ipra_subst onSelectors [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_selector]

theorem onSelectors_at (eq : Γ ⊢[PRAAx] onSelectors A B u v h) (hi : Γ ⊢[PRAAx] lt i v) :
    Γ ⊢[PRAAx] matEq (matMul A (selector v h i) (u*h) (v*h) h)
      (matMul B (selector v h i) (u*h) (v*h) h) (u*h) h := by
  ipra_elim eq at i with [hi] using [onSelectors,subst_matEq,subst_matMul,subst_selector]

theorem block_agreement (eq : Γ ⊢[PRAAx] onSelectors A B u v h)
    (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk A r c h) (blk B r c h) h h := by
  have hz := le_congr (zero_add h).eqSymm (.eqRefl _) (le_refl (Γ := Γ) h)
  exact matEq_trans (matEq_symm (selected_block A h hr hc))
    (matEq_trans (matEq_subMat (Order.mul_add_le_mul_of_lt hr) hz (onSelectors_at eq hc))
      (selected_block B h hr hc))

theorem matEq_of_selectors (eq : Γ ⊢[PRAAx] onSelectors A B u v h) :
    Γ ⊢[PRAAx] matEq A B (u*h) (v*h) := by
  apply matEq_of_blk
  ipra_enter [hr,hc] with [eq] using [subst_onSelectors,subst_matEq,subst_blk]
  exact block_agreement eq hr hc

#print axioms matEq_of_selectors
#print axioms row_in_field
#print axioms col_in_field

end LeanProofs.IPRA.Analysis.RationalBlockRank
