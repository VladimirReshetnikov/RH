import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnList
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Krylov matrices over the rationals

The columns start at X and each successive column applies T once more. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalKrylovMatrix

open_ipra
open RationalColumnList (pack subst_pack column)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body : PTm 2 :=
  let d := sndT (var 1)
  matMul (power (fstT (fstT (var 1))) d (var 0)) (sndT (fstT (var 1))) d d one

def krylov (T X d : PTm n) := pack body d d (pairT (pairT T X) d)

ipra_subst krylov [subst_pack]

private theorem body_at (T X d i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (pairT (pairT T X) d) ≐ matMul (power T d i) X d d one := by
  ipra_eval [body,subst_matMul,subst_power]

theorem krylov_at (T X : PTm n) {d i : PTm n} (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] matEq (matMul (krylov T X d) (stdCol d i) d d one)
      (matMul (power T d i) X d d one) d one :=
  matEq_trans (matMul_stdCol (krylov T X d) d d i hi)
    (matEq_trans (column body d (pairT (pairT T X) d) hi) (matEq_of_eq (body_at T X d i)))

theorem krylov_zero (T X : PTm n) {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] matEq (matMul (krylov T X d) (stdCol d zero) d d one) X d one := by
  refine matEq_trans (krylov_at T X (i := zero) hd) ?_
  ipra_rw [power_zero T d] using [subst_matEq,subst_matMul]
  exact matMul_id_left X d one

theorem krylov_succ (T X : PTm n) {d i : PTm n} (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] matEq (matMul (krylov T X d) (stdCol d (succ i)) d d one)
      (matMul T (matMul (krylov T X d) (stdCol d i) d d one) d d one) d one := by
  refine matEq_trans (krylov_at T X hi) ?_
  ipra_rw [power_succ T d i] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_assoc T (power T d i) X d d d one)
    (matMul_congr_right T d d one (matEq_symm (krylov_at T X (i := i) (le_of_lt hi))))

#print axioms subst_krylov
#print axioms krylov_at
#print axioms krylov_zero
#print axioms krylov_succ

end LeanProofs.IPRA.Analysis.RationalKrylovMatrix
