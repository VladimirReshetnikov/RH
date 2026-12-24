import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProduct
import IPRADerivations.Core.EvalTactics

/-! # Products with a linear action and a varying factor -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def actionStart : PTm 1 := fstT (fstT (var 0))

private def actionStep (A : PTm 2) : PTm 3 :=
  let z := sndT (fstT (var 2))
  let rest := sndT (var 2)
  let E := fstT rest
  let S := fstT (sndT rest)
  let d := sndT (sndT rest)
  algMul E d (inst2 A (var 0) z) (matMul S (var 1) d d one)

def actionProduct (A : PTm 2) (E e S d z k : PTm n) : PTm n :=
  ap2 (rec2 actionStart (actionStep A)) k (pairT (pairT e z) (pairT E (pairT S d)))

ipra_subst actionProduct

theorem actionProduct_zero (A : PTm 2) (E e S d z : PTm n) :
    Γ ⊢[PRAAx] actionProduct A E e S d z zero ≐ e := by
  ipra_eval [actionProduct,actionStart]

theorem actionProduct_succ (A : PTm 2) (E e S d z k : PTm n) :
    Γ ⊢[PRAAx] actionProduct A E e S d z (succ k) ≐
      algMul E d (inst2 A k z) (matMul S (actionProduct A E e S d z k) d d one) := by
  ipra_eval! [actionProduct,actionStep,subst_algMul,subst_inst2,subst_matMul]

#print axioms subst_actionProduct
#print axioms actionProduct_zero
#print axioms actionProduct_succ

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
