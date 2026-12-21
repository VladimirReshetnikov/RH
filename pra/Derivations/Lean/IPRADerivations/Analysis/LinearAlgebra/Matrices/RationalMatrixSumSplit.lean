import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitExpansion

/-! # Extensionality and splitting for sums of rational matrices

All comparisons are entrywise over the matrix square. In particular
no equality of matrix codes is needed to replace summands. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMatrixTraceAndProjectors (matSub_eq_of_add matAdd_exchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V W : PTm 2} {s N x y z j : PTm n}

def agrees (U V : PTm 2) (N x y s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 U (var 0) (Syn.shift x)) (inst2 V (var 0) (Syn.shift y)) (Syn.shift s) (Syn.shift s))

def splits (U V W : PTm 2) (N x y z s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 U (var 0) (Syn.shift x))
      (matAdd (inst2 V (var 0) (Syn.shift y)) (inst2 W (var 0) (Syn.shift z)) (Syn.shift s) (Syn.shift s))
      (Syn.shift s) (Syn.shift s))

ipra_subst agrees [Syn.shift_subst,Syn.subst_shift]
ipra_subst splits [Syn.shift_subst,Syn.subst_shift]

theorem agrees_at (h : Γ ⊢[PRAAx] agrees U V N x y s) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (inst2 U j x) (inst2 V j y) s s := by
  ipra_elim h at j with [hj] using [agrees,subst_matEq,subst_inst2]

theorem splits_at (h : Γ ⊢[PRAAx] splits U V W N x y z s) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (inst2 U j x) (matAdd (inst2 V j y) (inst2 W j z) s s) s s := by
  ipra_elim h at j with [hj] using [splits,subst_matEq,subst_matAdd,subst_inst2]

private theorem agree_up_to (h : Γ ⊢[PRAAx] agrees U V N x y s) (k : PTm n) :
    Γ ⊢[PRAAx] le k N ⟶ matEq (matSum U k x s) (matSum V k y s) s s := by
  ipra_binduct k using [subst_matEq,subst_matSum]
  · exact .impI (matEq_trans (matSum_zero _ _ _) (matEq_symm (matSum_zero _ _ _)))
  · ipra_step [ih] with [h] using [subst_agrees,subst_matEq,subst_matSum]
    ipra_enter [hj] with [ih,h]
    exact matEq_trans (matSum_succ _ _ _ _) (matEq_trans
      (matAdd_congr_matEq (ih.impE (le_of_lt hj)) (agrees_at h hj)) (matEq_symm (matSum_succ _ _ _ _)))

theorem sum_agrees (h : Γ ⊢[PRAAx] agrees U V N x y s) :
    Γ ⊢[PRAAx] matEq (matSum U N x s) (matSum V N y s) s s :=
  (agree_up_to h N).impE (le_refl _)

private theorem split_up_to (h : Γ ⊢[PRAAx] splits U V W N x y z s) (k : PTm n) :
    Γ ⊢[PRAAx] le k N ⟶ matEq (matSum U k x s) (matAdd (matSum V k y s) (matSum W k z s) s s) s s := by
  ipra_binduct k using [subst_matEq,subst_matAdd,subst_matSum]
  · refine .impI (matEq_trans (matSum_zero _ _ _) (matEq_symm ?_))
    exact matEq_trans (matAdd_congr_matEq (matSum_zero _ _ _) (matSum_zero _ _ _)) (matAdd_zero_left _ _ _)
  · ipra_step [ih] with [h] using [subst_splits,subst_matEq,subst_matAdd,subst_matSum]
    ipra_enter [hj] with [ih,h]
    refine matEq_trans (matSum_succ _ _ _ _) ?_
    refine matEq_trans (matAdd_congr_matEq (ih.impE (le_of_lt hj)) (splits_at h hj)) ?_
    exact matEq_trans (matAdd_exchange _ _ _ _ _ _)
      (matEq_symm (matAdd_congr_matEq (matSum_succ _ _ _ _) (matSum_succ _ _ _ _)))

theorem sum_complement (h : Γ ⊢[PRAAx] splits U V W N x y z s) :
    Γ ⊢[PRAAx] matEq (matSub (matSum U N x s) (matSum W N z s) s s) (matSum V N y s) s s :=
  matSub_eq_of_add ((split_up_to h N).impE (le_refl _)) (matEq_refl _ _ _)

#print axioms sum_agrees
#print axioms sum_complement

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
