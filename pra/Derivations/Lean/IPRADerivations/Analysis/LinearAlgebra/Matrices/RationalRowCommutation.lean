import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowAction

/-! # Commuting a row transformation past a left product

It suffices for rows mixed by a nonzero entry to use equal
right factors. This includes general block matrices on the left
and one right factor for each block. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (rationalEq_refl rationalEq_of_eq rationalEq_trans rationalEq_symm
  multiply_rationalEq_congr multiply_eq_zero_left)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalInnerInverse (nextRow_entry)
open RationalMatrixAlgebra
open RationalMatrixValuation (nextRow_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S : PTm 2}
  {C T P s r d z i j b : PTm n}

def respectsAt (C : PTm n) (S : PTm 2) (s r d z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    rationalEq (cell (Syn.shift C) (Syn.shift i) (var 0)) scalarZero ⋎
      matEq (inst2 S (var 0) (Syn.shift z)) (inst2 S (Syn.shift i) (Syn.shift z))
        (Syn.shift r) (Syn.shift d))

def respects (C : PTm n) (S : PTm 2) (s r d z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    respectsAt (Syn.shift C) S (Syn.shift s) (Syn.shift r) (Syn.shift d) (Syn.shift z) (var 0))

ipra_subst respectsAt [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_matEq,
  subst_rationalEq,subst_scalarZero,subst_cell]
ipra_subst respects [Syn.subst_shift,Syn.shift_subst,subst_respectsAt]

theorem respects_at (h : Γ ⊢[PRAAx] respects C S s r d z)
    (hi : Γ ⊢[PRAAx] lt i s) (hb : Γ ⊢[PRAAx] lt b s) :
    Γ ⊢[PRAAx] rationalEq (cell C i b) scalarZero ⋎
      matEq (inst2 S b z) (inst2 S i z) r d := by
  ipra_elim h at i with [hi] using [respects,subst_respectsAt]
    at b with [hb] using [respectsAt,subst_inst2,subst_matEq,subst_cell,subst_rationalEq,subst_scalarZero]

theorem actRows_at (S : PTm 2) (T r z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rationalEq (cell (actRows S T s r d z) i j)
      (cell (matMul T (inst2 S i z) s r d) i j) := by
  have row := matEq_trans (actRows_row S T r d z hi) (nextRow_mul _ _ _ _ hi)
  exact ipra_chain rationalEq_trans [rationalEq_of_eq (nextRow_entry _ _ hj).eqSymm,
    matEq_at row (zero_lt_succ zero) hj, rationalEq_of_eq (nextRow_entry _ _ hj)]

theorem actRows_left_at (h : Γ ⊢[PRAAx] respects C S s r d z)
    (a : Γ ⊢[PRAAx] matEq (matMul C T s s r) P s r)
    (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul C (actRows S T s r d z) s s d) i j)
      (cell (actRows S P s r d z) i j) := by
  have fixed := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) C T (inst2 S i z) s s r d))
    (matMul_congr_left _ _ _ _ a)
  refine rationalEq_trans (rationalEq_of_eq (matMul_cell_ext hi hj hi hj ?_))
    (rationalEq_trans (matEq_at fixed hi hj) (rationalEq_symm (actRows_at S P r z hi hj)))
  ipra_enter [hb] with [hi,hj,h] using
    [subst_respects,subst_actRows,subst_matMul,subst_inst2,subst_cell,subst_multiply]
  ipra_rcases respects_at h hi hb as zero | same with [hj,hb]
  · exact (multiply_eq_zero_left zero).eqTrans (multiply_eq_zero_left zero).eqSymm
  · refine multiply_rationalEq_congr (rationalEq_refl _) ?_
    exact rationalEq_trans (actRows_at S _ _ _ hb hj)
      (matEq_at (matMul_congr_right _ _ _ _ same) hb hj)

theorem actRows_left (h : Γ ⊢[PRAAx] respects C S s r d z)
    (a : Γ ⊢[PRAAx] matEq (matMul C T s s r) P s r) :
    Γ ⊢[PRAAx] matEq (matMul C (actRows S T s r d z) s s d) (actRows S P s r d z) s d := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h,a] using
    [subst_respects,subst_matEq,subst_actRows,subst_matMul,subst_cell,subst_rationalEq]
  exact actRows_left_at h a hi hj

#print axioms respects_at
#print axioms actRows_at
#print axioms actRows_left_at
#print axioms actRows_left

end LeanProofs.IPRA.Analysis.RationalRowProducts
