import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Right multiplication distributes over a finite sum of square matrices -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_left)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightBody (F : PTm 2) : PTm 2 :=
  let m := sndT (sndT (var 1 : PTm 2))
  matMul (inst2 F (var 0) (fstT (var 1))) (fstT (sndT (var 1))) m m m

theorem right_at (F : PTm 2) (x Q m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightBody F) i (pairT x (pairT Q m)) ≐ matMul (inst2 F i x) Q m m m := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x (pairT Q m)] (rightBody F) ≐ _
  simp only [rightBody,subst_matMul,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_matMul,subst_inst2]

theorem sum_right (F : PTm 2) (N x Q m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matSum F N x m) Q m m m)
      (matSum (rightBody F) N (pairT x (pairT Q m)) m) m m := by
  ipra_binduct N using [subst_matEq,subst_matMul,subst_matSum]
  · exact matEq_trans (matMul_congr_left Q m m m (matSum_zero F x m))
      (matEq_trans (matMul_zero_left m m m Q) (matEq_symm (matSum_zero _ _ _)))
  · ipra_step [ih] using [subst_matEq,subst_matMul,subst_matSum]
    refine matEq_trans (matMul_congr_left _ _ _ _ (matSum_succ F _ _ _)) ?_
    refine matEq_trans (matMul_add_left _ _ _ _ _ _) ?_
    refine matEq_trans ?_ (matEq_symm (matSum_succ (rightBody F) _ _ _))
    exact matAdd_congr_matEq ih (matEq_of_eq (right_at F _ _ _ _).eqSymm)

#print axioms right_at
#print axioms sum_right

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
