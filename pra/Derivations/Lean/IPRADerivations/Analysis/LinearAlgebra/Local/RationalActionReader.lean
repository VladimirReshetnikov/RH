import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductAction

/-! # The action of an algebra map as a binary term -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicProduct (respects respects_at)
open RationalMatrixAlgebra (matMul subst_matMul matEq matEq_trans matEq_symm matMul_congr_right)
open RationalMatrixScaling (scaleMat scaleMat_mul_left)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul)

def actionReader (S d : PTm 1) : PTm 2 :=
  let up (V : PTm 1) := inst1 V (var 1)
  matMul (up S) (var 0) (up d) (up d) one

theorem actionReader_at (S d X : PTm 1) :
    inst2 (actionReader S d) X (var 0) = matMul S X d d one := by
  change Syn.subst ![X,var 0] (actionReader S d) = _
  simp only [actionReader,subst_matMul,InductTactics.subst_one,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem action_product {k : ℕ} {Γ : List (Fm PTm k)} {E e d S X Y Z a : PTm k}
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) (act : Γ ⊢[PRAAx] respects E S d)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat a Z d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d (matMul S X d d one) (matMul S Y d d one))
      (scaleMat a (matMul S Z d d one) d one) d one :=
  ipra_chain matEq_trans [matEq_symm (respects_at comm act X Y),matMul_congr_right S d d one eq,
    scaleMat_mul_left a S Z d d one]

#print axioms actionReader_at
#print axioms action_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
