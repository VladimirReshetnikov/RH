import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedSubgroup
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMonomialRotate
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCosetCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionPeriod
import IPRADerivations.Foundations.GeneratedModels.BoxRotation

/-! # Stability of the balanced subgroup under the periodic action -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2150000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory rotateBox rotateBox_at rotateBox_last box_sum_rotateBox)
open RationalMatrixAlgebra (matEq matMul matEq_trans matEq_symm matMul_congr_right)
open RationalCyclicProduct (respects_at)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}

theorem PeriodicAction.rotate_product {k : PTm 1} (t : PeriodicAction M x p S (succ k))
    (V : PTm 2) (A : PTm 3) (q : PTm 1) :
    matEq (matMul S (orbitMonomial V A p.E p.e S p.d q (succ k) (var 0)) p.d p.d one)
      (orbitMonomial V (rotateBox A k) p.E p.e S p.d q (succ k) (var 0))
      p.d one ∈ theory M x :=
  t.orbitMonomial_rotate V (fun _ j hi _ => rotateBox_at A j hi) (fun j _ => rotateBox_last A k j)

/-- Rotating both witnesses preserves their equal totals and acts on their ratio. -/
theorem BalancedOrbit.action (h : BalancedOrbit M x p S n q V v)
    (t : PeriodicAction M x p S n) :
    BalancedOrbit M x p S n q V (matMul S v p.d p.d one) := by
  let k := pred n
  have e := t.succ_pred
  have r := t.change_period e
  obtain ⟨A,B,ht,hp⟩ := h.change_length e
  apply BalancedOrbit.change_length (n := succ k) _ (ipra_fact [e] => e.eqSymm)
  refine ⟨rotateBox A k,rotateBox B k,?_,?_⟩
  · ipra_derive [ht,a := box_sum_rotateBox (M := M) (x := x) A k q,
      b := box_sum_rotateBox (M := M) (x := x) B k q]
    exact a.eqSymm.eqTrans (ht.eqTrans b)
  ipra_derive [ord := t.source,act := t.action,hp,a := r.rotate_product V A q,
    b := r.rotate_product V B q]
  have comm := ord.andE₁.andE₁
  have eq := matEq_trans (matEq_symm a) (matEq_trans (matMul_congr_right S p.d p.d one hp)
    (respects_at comm act v (orbitMonomial V B p.E p.e S p.d q (succ k) (var 0))))
  ipra_alg_expr comm with [eq,b]
  rw [eq,b]

theorem PeriodicAction.balanced_stable (t : PeriodicAction M x p S n) (V : PTm 2) (q : PTm 1) :
    StableCongruence M x p S (UnitCoset M x p (BalancedOrbit M x p S n q V)) :=
  stable_cosets t fun _ h => h.action t

#print axioms PeriodicAction.rotate_product
#print axioms BalancedOrbit.action
#print axioms PeriodicAction.balanced_stable

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
