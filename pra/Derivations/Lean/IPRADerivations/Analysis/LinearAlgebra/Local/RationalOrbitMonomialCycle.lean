import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedRotation

/-! # Cycling exponent tables over an arbitrary positive period -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory rotateBox box_sum_rotateBox)
open LeanProofs.IPRA.RectangularSums (boxSum subst_boxSum)
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n : PTm 1}

theorem PeriodicAction.cycle_product (t : PeriodicAction M x p S n)
    (V : PTm 2) (A : PTm 3) (q : PTm 1) :
    matEq (matMul S (orbitMonomial V A p.E p.e S p.d q n (var 0)) p.d p.d one)
      (orbitMonomial V (rotateBox A (pred n)) p.E p.e S p.d q n (var 0))
      p.d one ∈ theory M x := by
  have e := t.succ_pred
  have h := (t.change_period e).rotate_product V A q
  ipra_derive [e,h]
  have r := e.eqSymm
  ipra_rw [r] at h using [subst_matEq,subst_matMul,subst_orbitMonomial]
  exact h

theorem PeriodicAction.cycle_sum (t : PeriodicAction M x p S n) (A : PTm 3) (q : PTm 1) :
    (boxSum A n q (var 0) ≐ boxSum (rotateBox A (pred n)) n q (var 0)) ∈ theory M x := by
  ipra_derive [e := t.succ_pred,h := box_sum_rotateBox (M := M) (x := x) A (pred n) q]
  have r := e.eqSymm
  ipra_rw [r] at h using [subst_boxSum]
  exact h

#print axioms PeriodicAction.cycle_product
#print axioms PeriodicAction.cycle_sum

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
