import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowCommutation

/-! # Transporting row actions between different index sets

A rectangular left map can copy, contract or omit coordinates.
It carries a row action S to a row action R if the two actions
use the same matrix at every pair joined by a nonzero entry. -/

set_option autoImplicit false
set_option maxHeartbeats 2040000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (rationalEq_refl rationalEq_of_eq rationalEq_trans rationalEq_symm
  multiply_rationalEq_congr multiply_eq_zero_left)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {S R : PTm 2}
  {C h s r d x y i j t : PTm n}

def matchesAt (C : PTm n) (S R : PTm 2) (s x y i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    rationalEq (cell (Syn.shift C) (Syn.shift i) (var 0)) scalarZero ⋎
      (inst2 S (var 0) (Syn.shift x) ≐ inst2 R (Syn.shift i) (Syn.shift y)))

ipra_subst matchesAt [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_rationalEq,
  subst_scalarZero,subst_cell]

def carries (C : PTm n) (S R : PTm 2) (h s x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    matchesAt (Syn.shift C) S R (Syn.shift s) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst carries [Syn.subst_shift,Syn.shift_subst,subst_matchesAt]

theorem carries_at (a : Γ ⊢[PRAAx] carries C S R h s x y)
    (hi : Γ ⊢[PRAAx] lt i h) (ht : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] rationalEq (cell C i t) scalarZero ⋎ (inst2 S t x ≐ inst2 R i y) := by
  ipra_elim a at i with [hi] using [carries,subst_matchesAt]
    at t with [ht] using [matchesAt,subst_inst2,subst_cell,subst_rationalEq,subst_scalarZero]

theorem transfer_at (A r : PTm n) (a : Γ ⊢[PRAAx] carries C S R h s x y)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul C (actRows S A s r d x) h s d) i j)
      (cell (actRows R (matMul C A h s r) h r d y) i j) := by
  have fixed := matEq_symm (matMul_assoc (Γ := Γ) C A (inst2 R i y) h s r d)
  refine rationalEq_trans (rationalEq_of_eq (matMul_cell_ext hi hj hi hj ?_))
    (rationalEq_trans (matEq_at fixed hi hj) (rationalEq_symm (actRows_at R _ r y hi hj)))
  ipra_enter [ht] with [hi,hj,a] using
    [subst_carries,subst_actRows,subst_matMul,subst_inst2,subst_cell,subst_multiply]
  ipra_rcases carries_at a hi ht as zero | same with [hj,ht]
  · exact (multiply_eq_zero_left zero).eqTrans (multiply_eq_zero_left zero).eqSymm
  · refine multiply_rationalEq_congr (rationalEq_refl _) ?_
    exact rationalEq_trans (actRows_at S _ _ _ ht hj)
      (matEq_at (matMul_congr_right _ _ _ _ (matEq_of_eq same)) ht hj)

theorem transfer (A r d : PTm n) (a : Γ ⊢[PRAAx] carries C S R h s x y) :
    Γ ⊢[PRAAx] matEq (matMul C (actRows S A s r d x) h s d)
      (actRows R (matMul C A h s r) h r d y) h d := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [a] using
    [subst_carries,subst_actRows,subst_matMul,subst_cell,subst_rationalEq]
  exact transfer_at _ _ a hi hj

#print axioms carries_at
#print axioms transfer_at
#print axioms transfer

end LeanProofs.IPRA.Analysis.RationalRowProducts
