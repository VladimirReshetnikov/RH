import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixReindex
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagSign

/-! # Sign-reversing permutations of rational matrix sums

A permutation that reverses the signs of all summands forces the
sum to vanish. The permutation need not be an involution. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalBlockTriangular (matNeg matNeg_congr_matEq subst_matNeg zeroMat)
open RationalGreedySubspaceSelection (matSum)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalNaturalScaling (zero_of_self_negative)
open RationalPermutationSum (permutes subst_permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F p q : PTm 2} {M N x s z : PTm n}

def reverses (F p q : PTm 2) (N x s z : PTm n) :=
  permutes p q N z ⋏
    Fm.all (lt (var 0) (Syn.shift N) ⟶
      matEq (inst2 F (inst2 p (var 0) (Syn.shift z)) (Syn.shift x))
        (matNeg (inst2 F (var 0) (Syn.shift x)) (Syn.shift s) (Syn.shift s))
        (Syn.shift s) (Syn.shift s))

ipra_subst reverses [Syn.shift_subst,Syn.subst_shift,subst_permutes,subst_matEq,subst_matNeg]

theorem reverses_at {i : PTm n} (flip : Γ ⊢[PRAAx] reverses F p q N x s z)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (inst2 F (inst2 p i z) x) (matNeg (inst2 F i x) s s) s s := by
  ipra_elim flip.andE₂ at i with [hi] using [subst_matEq,subst_inst2,subst_matNeg]

private theorem minus (A s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matNeg (identityMat s) s s) A s s s) (matNeg A s s) s s :=
  matEq_trans (matMul_neg_left (identityMat s) A s s s) (matNeg_congr_matEq (matMul_id_left A s s))

theorem sum_reversed (flip : Γ ⊢[PRAAx] reverses F p q N x s z) :
    Γ ⊢[PRAAx] matEq (matSum F N x s) (matNeg (matSum F N x s) s s) s s := by
  have rel : Γ ⊢[PRAAx] corresponds F F p (matNeg (identityMat s) s s) s N x x z := by
    unfold corresponds
    ipra_enter [hi] with [flip] using [subst_reverses,subst_matEq,subst_matMul,subst_matNeg,
      subst_inst2,subst_identityMat]
    exact matEq_trans (reverses_at flip hi) (matEq_symm (minus _ _))
  exact matEq_trans (sum_left flip.andE₁ rel) (minus _ _)

theorem reversed_value (value : Γ ⊢[PRAAx] matEq M (matSum F N x s) s s)
    (flip : Γ ⊢[PRAAx] reverses F p q N x s z) :
    Γ ⊢[PRAAx] matEq M (matNeg M s s) s s :=
  matEq_trans value (matEq_trans (sum_reversed flip) (matNeg_congr_matEq (matEq_symm value)))

theorem sum_zero_of_reversal (flip : Γ ⊢[PRAAx] reverses F p q N x s z) :
    Γ ⊢[PRAAx] matEq (matSum F N x s) (zeroMat s s) s s :=
  zero_of_self_negative (sum_reversed flip)

#print axioms reverses_at
#print axioms sum_reversed
#print axioms reversed_value
#print axioms sum_zero_of_reversal

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
