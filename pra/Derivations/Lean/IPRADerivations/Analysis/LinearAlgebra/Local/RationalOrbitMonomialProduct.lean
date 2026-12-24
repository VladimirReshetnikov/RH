import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMonomial
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomialProduct

/-! # Addition of exponent tables under a periodic action -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct (actionProduct_mul actionProduct_congr)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {A B C : PTm 3}
  {S n k q z : PTm 1}

theorem PeriodicAction.orbitMonomial_unit (t : PeriodicAction M x p S n) (A : PTm 3) (k : PTm 1)
    (seeds : ∀ j, lt j q ∈ theory M x → UnitColumn M x p (inst2 V j z)) :
    UnitColumn M x p (orbitMonomial V A p.E p.e S p.d q k z) := by
  apply t.unit_product
  intro i _
  apply UnitColumn.of_code (monomial_unit t.source A i seeds)
  ipra_derive []
  exact orbitRow_at _ _ _ _ _ _ _ _

theorem orbitMonomial_congr₂ (E e S d : PTm 1) {V W : PTm 2} {A B : PTm 3} {k q y z : PTm 1}
    (hv : ∀ j, lt j q ∈ theory M x → (inst2 V j y ≐ inst2 W j z) ∈ theory M x)
    (h : ∀ i j, lt i k ∈ theory M x → lt j q ∈ theory M x →
      (inst3 A i j y ≐ inst3 B i j z) ∈ theory M x) :
    matEq (orbitMonomial V A E e S d q k y) (orbitMonomial W B E e S d q k z)
      d one ∈ theory M x := by
  apply actionProduct_congr
  intro i hi
  have row := monomial_congr₂ E e d hv (fun j hj => h i j hi hj)
  ipra_derive [row]
  ipra_rw [orbitRow_at V A E e d q i y,orbitRow_at W B E e d q i z] using [subst_matEq]
  exact row

theorem orbitMonomial_congr (E e S d : PTm 1) (V : PTm 2)
    (h : ∀ i j, lt i k ∈ theory M x → lt j q ∈ theory M x →
      (inst3 A i j z ≐ inst3 B i j z) ∈ theory M x) :
    matEq (orbitMonomial V A E e S d q k z) (orbitMonomial V B E e S d q k z)
      d one ∈ theory M x := by
  refine orbitMonomial_congr₂ E e S d (V := V) (W := V) ?_ h
  intro j _
  ipra_derive []
  exact .eqRefl _

theorem PeriodicAction.orbitMonomial_mul (t : PeriodicAction M x p S n) (V : PTm 2)
    (h : ∀ i j, lt i k ∈ theory M x → lt j q ∈ theory M x →
      (inst3 C i j z ≐ inst3 A i j z + inst3 B i j z) ∈ theory M x) :
    matEq (orbitMonomial V C p.E p.e S p.d q k z)
      (algMul p.E p.d (orbitMonomial V A p.E p.e S p.d q k z)
        (orbitMonomial V B p.E p.e S p.d q k z)) p.d one ∈ theory M x := by
  have comm := ipra_fact [ord := t.source] => ord.andE₁.andE₁
  apply actionProduct_mul comm t.action
  intro i hi
  have row := monomial_mul t.source V (fun j hj => h i j hi hj)
  ipra_derive [row]
  ipra_rw [orbitRow_at V C p.E p.e p.d q i z,orbitRow_at V A p.E p.e p.d q i z,
    orbitRow_at V B p.E p.e p.d q i z] using [subst_matEq,subst_algMul]
  exact row

#print axioms PeriodicAction.orbitMonomial_unit
#print axioms orbitMonomial_congr₂
#print axioms orbitMonomial_congr
#print axioms PeriodicAction.orbitMonomial_mul

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
