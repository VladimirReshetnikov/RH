import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSumTransport

/-! # A right multiplier and a permutation in a finite matrix sum -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra
open RationalPermutationSum (permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correspondsRight (F B p : PTm 2) (U s N x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 F (inst2 p (var 0) (Syn.shift z)) (Syn.shift x))
      (matMul (inst2 B (var 0) (Syn.shift y)) (Syn.shift U) (Syn.shift s) (Syn.shift s) (Syn.shift s))
      (Syn.shift s) (Syn.shift s))

ipra_subst correspondsRight [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_inst2]

theorem correspondsRight_at {F B p : PTm 2} {U s N x y z i : PTm n}
    (h : Γ ⊢[PRAAx] correspondsRight F B p U s N x y z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (inst2 F (inst2 p i z) x) (matMul (inst2 B i y) U s s s) s s := by
  ipra_elim h at i with [hi] using [correspondsRight,subst_matEq,subst_inst2,subst_matMul]

theorem sum_corresponds_right {F B p q : PTm 2} {U s N x y z : PTm n}
    (perm : Γ ⊢[PRAAx] permutes p q N z) (h : Γ ⊢[PRAAx] correspondsRight F B p U s N x y z) :
    Γ ⊢[PRAAx] matEq (matSum F N x s) (matMul (matSum B N y s) U s s s) s s := by
  refine matEq_symm (matEq_trans (sum_transport (B := identityMat s) perm ?_) (matMul_id_left _ _ _))
  unfold permutedFactors
  ipra_enter [hi] with [h] using [subst_correspondsRight,subst_matEq,subst_matMul,
    subst_identityMat,subst_inst2]
  exact matEq_trans (matEq_symm (correspondsRight_at h hi)) (matEq_symm (matMul_id_left _ _ _))

#print axioms correspondsRight_at
#print axioms sum_corresponds_right

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
