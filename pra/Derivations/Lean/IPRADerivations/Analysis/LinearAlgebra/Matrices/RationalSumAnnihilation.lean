import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

/-! # Finite sums of matrices with a common kernel

A finite sum kills every column killed by all its terms. For summands
of the form XᵀX, `RationalBlockTriangular.matMul_zero_pair_right`
applied to Xᵀ reduces the individual test to X. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left matAdd_congr_matEq
  matAdd_zero_left)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {N y m W i : PTm n}

def killsEach (F : PTm 2) (N y m W : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (inst2 F (var 0) (Syn.shift y)) (Syn.shift W) (Syn.shift m)
      (Syn.shift m) (Syn.shift m)) (zeroMat (Syn.shift m) (Syn.shift m)) (Syn.shift m) (Syn.shift m))

ipra_subst killsEach [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_inst2,subst_zeroMat]

theorem killsEach_at (h : Γ ⊢[PRAAx] killsEach F N y m W) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matMul (inst2 F i y) W m m m) (zeroMat m m) m m := by
  ipra_elim h at i with [hi] using [killsEach,subst_matEq,subst_matMul,subst_inst2,subst_zeroMat]

theorem matSum_kills (h : Γ ⊢[PRAAx] killsEach F N y m W) :
    Γ ⊢[PRAAx] matEq (matMul (matSum F N y m) W m m m) (zeroMat m m) m m := by
  ipra_binduct_upto N using [subst_matEq,subst_matMul,subst_matSum,subst_zeroMat]
  · exact matEq_trans (matMul_congr_left W m m m (matSum_zero F y m)) (matMul_zero_left m m m W)
  · ipra_step [ih,hi] with [h] using [subst_matEq,subst_matMul,subst_matSum,subst_zeroMat,subst_killsEach]
    exact ipra_chain matEq_trans [matMul_congr_left _ _ _ _ (matSum_succ F _ _ _),
      matMul_add_left _ _ _ _ _ _, matAdd_congr_matEq ih (killsEach_at h hi), matAdd_zero_left _ _ _]

#print axioms killsEach_at
#print axioms matSum_kills

end LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection
