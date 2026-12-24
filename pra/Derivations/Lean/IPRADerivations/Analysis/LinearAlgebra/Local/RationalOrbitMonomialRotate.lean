import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMonomial
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomialProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductRotation

/-! # Rotating exponent rows applies the periodic action to their product -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct (actionProduct_rotate)
open RationalMatrixAlgebra (matEq matMul matEq_of_eq matEq_trans)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S k : PTm 1}

theorem PeriodicAction.orbitMonomial_rotate (t : PeriodicAction M x p S (succ k))
    (V : PTm 2) {A B : PTm 3} {q z : PTm 1}
    (row : ∀ i j, lt i k ∈ theory M x → lt j q ∈ theory M x →
      (inst3 B i j z ≐ inst3 A (succ i) j z) ∈ theory M x)
    (wrap : ∀ j, lt j q ∈ theory M x → (inst3 B k j z ≐ inst3 A zero j z) ∈ theory M x) :
    matEq (matMul S (orbitMonomial V A p.E p.e S p.d q (succ k) z) p.d p.d one)
      (orbitMonomial V B p.E p.e S p.d q (succ k) z) p.d one ∈ theory M x := by
  let w := orbitData p.E p.e p.d q z
  have link (i j : PTm 1) (h : ∀ r, lt r q ∈ theory M x →
      (inst3 B i r z ≐ inst3 A j r z) ∈ theory M x) :
      matEq (inst2 (orbitRow V B) i w) (inst2 (orbitRow V A) j w) p.d one ∈ theory M x := by
    ipra_derive [eq := monomial_congr p.E p.e p.d V h]
    exact matEq_trans (matEq_of_eq (orbitRow_at V B p.E p.e p.d q i z))
      (matEq_trans eq (matEq_of_eq (orbitRow_at V A p.E p.e p.d q j z).eqSymm))
  have comm := ipra_fact [ord := t.source] => ord.andE₁.andE₁
  exact actionProduct_rotate comm t.action t.unit t.period
    (fun i hi => link i (succ i) (fun j hj => row i j hi hj)) (link k zero wrap)

#print axioms PeriodicAction.orbitMonomial_rotate

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
