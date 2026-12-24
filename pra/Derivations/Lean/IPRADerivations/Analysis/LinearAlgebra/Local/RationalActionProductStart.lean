import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductRecurrence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Dependence of the action product on the initial column -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open RationalCyclicAction (power power_zero power_succ subst_power)
open RationalMatrixAlgebra (matMul_id_left matMul_assoc)
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)
open RationalStarAlgebraTraceForm (algMul isCommRatAlg subst_algMul)

variable {M : PRAModel} {x : M.V} {E e S d z k : PTm 1} {A B C : PTm 2}

/-- Changing the initial column contributes its image under the iterated action. -/
theorem actionProduct_start (A : PTm 2) (u z k : PTm 1)
    (comm : isCommRatAlg E e d ∈ theory M x) (act : respects E S d ∈ theory M x) :
    matEq (actionProduct A E u S d z k)
      (algMul E d (actionProduct A E e S d z k) (matMul (power S d k) u d d one)) d one ∈
      theory M x := by
  let s := Syn.shift S
  let m := Syn.shift d
  refine actionProduct_unique A E u S d z k
    (fun i => algMul E d (actionProduct A E e S d z i) (matMul (power S d i) u d d one))
    (algMul (Syn.shift E) m
      (actionProduct A (Syn.shift E) (Syn.shift e) s m (Syn.shift z) (var 0))
      (matMul (power s m (var 0)) (Syn.shift u) m m one)) ?_ ?_ ?_
  · intro i
    simp only [s,m,subst_algMul,subst_actionProduct,subst_matMul,subst_power,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,InductTactics.subst_one]
  · ipra_derive [comm,id := of_derivation (M := M) (x := x) .nil (matMul_id_left u d one)]
    ipra_rw [actionProduct_zero A E e S d z,power_zero S d]
      using [subst_matEq,subst_algMul,subst_matMul]
    ipra_alg_expr comm with [id]
    rw [id,_root_.one_mul]
  intro i hi
  ipra_derive [comm,act,a := of_derivation (M := M) (x := x) .nil
    (matMul_assoc S (power S d i) u d d d one)]
  ipra_rw [actionProduct_succ A E e S d z i,power_succ S d i]
    using [subst_matEq,subst_algMul,subst_matMul]
  have m := respects_at comm act (actionProduct A E e S d z i) (matMul (power S d i) u d d one)
  ipra_alg_expr comm with [m,a]
  rw [m,a,_root_.mul_assoc]

#print axioms actionProduct_start

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
