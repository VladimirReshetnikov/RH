import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixReindex
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurRead
import IPRADerivations.Core.SpecializeTactic

/-! # Transporting a matrix through a permuted family

The identities Fᵢ A = B Gₚ₍ᵢ₎ imply (∑ Fᵢ) A = B (∑ Gᵢ).
The two families may use different parameters and programs. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (sum_right right_at)
open RationalPermutationSum (permutes subst_permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q F G : PTm 2} {A B N m x y z : PTm n}

def permutedFactors (F G p : PTm 2) (A B N m x y z : PTm n) :=
  let mul := fun X Y => matMul X Y (Syn.shift m) (Syn.shift m) (Syn.shift m)
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (mul (inst2 F (var 0) (Syn.shift x)) (Syn.shift A))
      (mul (Syn.shift B) (inst2 G (inst2 p (var 0) (Syn.shift z)) (Syn.shift y)))
      (Syn.shift m) (Syn.shift m))

ipra_subst permutedFactors [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_inst2]

theorem sum_transport (perm : Γ ⊢[PRAAx] permutes p q N z)
    (eq : Γ ⊢[PRAAx] permutedFactors F G p A B N m x y z) :
    Γ ⊢[PRAAx] matEq (matMul (matSum F N x m) A m m m)
      (matMul B (matSum G N y m) m m m) m m := by
  have rev : Γ ⊢[PRAAx] permutes q p N z := .andI perm.andE₂.andE₁
    (.andI perm.andE₁ (.andI perm.andE₂.andE₂.andE₂ perm.andE₂.andE₂.andE₁))
  refine matEq_trans (sum_right _ _ _ _ _) (sum_left rev ?_)
  unfold corresponds
  ipra_enter [hi] with [perm,eq] using [subst_permutes,subst_permutedFactors,subst_matEq,
    subst_matMul,subst_inst2]
  ipra_scope i sh Δ shifting [z]
  have hj := range_at _ _ _ _ perm.andE₂.andE₁ hi
  have back := inverse_at _ _ _ _ _ perm.andE₂.andE₂.andE₂ hi
  ipra_specialize eq at (inst2 q i z') as step with [hj] using [permutedFactors,subst_matEq,
    subst_matMul,subst_inst2]
  ipra_rw [back] at step using [subst_matEq,subst_matMul,subst_inst2]
  ipra_rw [right_at] using [subst_matEq]
  exact step

#print axioms sum_transport

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
