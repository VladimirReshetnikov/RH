import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSectionRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

/-! # Row spaces are closed under finite linear combinations

For rectangular summands we read the upper left r by m block of
the existing square matrix sum. Only those entries of each summand
are used, so its code outside the block is unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matMul_zero_left matMul_zero_pair_right
  matAdd subst_matAdd matAdd_at matAdd_congr_matEq matAdd_zero_left)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {B A D b r m l N y M i : PTm n}

theorem inRows_zero (B b m r : PTm n) :
    Γ ⊢[PRAAx] inRows B (zeroMat r m) b m r :=
  factor_zero (matMul_zero_left _ _ _ _)

theorem inRows_of_matEq (e : Γ ⊢[PRAAx] matEq D A r m) (h : Γ ⊢[PRAAx] inRows B A b m r) :
    Γ ⊢[PRAAx] inRows B D b m r :=
  rows_of_factor (matEq_trans e h)

theorem inRows_add (h : Γ ⊢[PRAAx] inRows B A b m r) (k : Γ ⊢[PRAAx] inRows B D b m r) :
    Γ ⊢[PRAAx] inRows B (matAdd A D r m) b m r := by
  have z := kernel_zero (Γ := Γ) B b m
  exact factor_zero (ipra_chain matEq_trans [matMul_add_left _ _ _ _ _ _,
    matAdd_congr_matEq (rows_kill h z) (rows_kill k z), matAdd_zero_left _ _ _])

theorem inRows_mul (V l : PTm n) (h : Γ ⊢[PRAAx] inRows B A b m r) :
    Γ ⊢[PRAAx] inRows B (matMul V A l r m) b m l :=
  factor_zero (matMul_zero_pair_right V l (rows_kill h (kernel_zero _ _ _)))

theorem inRows_trans (h : Γ ⊢[PRAAx] inRows B A b m r) (k : Γ ⊢[PRAAx] inRows A D r m l) :
    Γ ⊢[PRAAx] inRows B D b m l :=
  factor_zero (rows_kill k (rows_kill h (kernel_zero _ _ _)))

def eachInRows (F : PTm 2) (N y B b m r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inRows (Syn.shift B) (inst2 F (var 0) (Syn.shift y)) (Syn.shift b) (Syn.shift m) (Syn.shift r))

ipra_subst eachInRows [Syn.shift_subst,Syn.subst_shift,subst_inRows,subst_inst2]

theorem eachInRows_at (h : Γ ⊢[PRAAx] eachInRows F N y B b m r) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inRows B (inst2 F i y) b m r := by
  ipra_elim h at i with [hi] using [eachInRows,subst_inRows,subst_inst2]

theorem matSum_zero_rect (F : PTm 2) (y : PTm n)
    (hr : Γ ⊢[PRAAx] le r M) (hm : Γ ⊢[PRAAx] le m M) :
    Γ ⊢[PRAAx] matEq (matSum F zero y M) (zeroMat r m) r m := by
  have e := matSum_zero (Γ := Γ) F y M
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hr,hm,e] using [subst_matEq,subst_cell,subst_rationalEq,subst_matSum,subst_zeroMat]
  have a := lt_of_lt_of_le hi hr
  have b := lt_of_lt_of_le hj hm
  refine rationalEq_trans (matEq_at e a b) (rationalEq_of_eq ?_)
  exact (zeroMat_at _ _ _ _ a b).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm

theorem matSum_succ_rect (F : PTm 2) (N y : PTm n)
    (hr : Γ ⊢[PRAAx] le r M) (hm : Γ ⊢[PRAAx] le m M) :
    Γ ⊢[PRAAx] matEq (matSum F (succ N) y M) (matAdd (matSum F N y M) (inst2 F N y) r m) r m := by
  have e := matSum_succ (Γ := Γ) F N y M
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hr,hm,e] using [subst_matEq,subst_cell,subst_rationalEq,subst_matSum,
    subst_matAdd,subst_inst2]
  have a := lt_of_lt_of_le hi hr
  have b := lt_of_lt_of_le hj hm
  refine rationalEq_trans (matEq_at e a b) (rationalEq_of_eq ?_)
  exact (matAdd_at _ _ _ _ _ _ a b).eqTrans (matAdd_at _ _ _ _ _ _ hi hj).eqSymm

theorem inRows_matSum_rect (hr : Γ ⊢[PRAAx] le r M) (hm : Γ ⊢[PRAAx] le m M)
    (h : Γ ⊢[PRAAx] eachInRows F N y B b m r) :
    Γ ⊢[PRAAx] inRows B (matSum F N y M) b m r := by
  ipra_binduct_upto N using [subst_inRows,subst_matSum]
  · exact inRows_of_matEq (matSum_zero_rect F y hr hm) (inRows_zero _ _ _ _)
  · ipra_step [ih,hi] with [hr,hm,h] using [subst_inRows,subst_matSum,subst_eachInRows]
    exact inRows_of_matEq (matSum_succ_rect F _ _ hr hm) (inRows_add ih (eachInRows_at h hi))

theorem inRows_matSum (h : Γ ⊢[PRAAx] eachInRows F N y B b m m) :
    Γ ⊢[PRAAx] inRows B (matSum F N y m) b m m :=
  inRows_matSum_rect (le_refl m) (le_refl m) h

#print axioms inRows_zero
#print axioms inRows_of_matEq
#print axioms inRows_add
#print axioms inRows_mul
#print axioms inRows_trans
#print axioms eachInRows_at
#print axioms matSum_zero_rect
#print axioms matSum_succ_rect
#print axioms inRows_matSum_rect
#print axioms inRows_matSum

end LeanProofs.IPRA.Analysis.RationalInnerInverse
