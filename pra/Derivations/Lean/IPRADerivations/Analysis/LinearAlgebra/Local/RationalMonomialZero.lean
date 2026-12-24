import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMonomial
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductLaw
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdentityAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSteps

/-! # Monomials with zero exponents give the identity -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct (actionProduct actionProduct_constant orbitProduct_unit)
open RationalMatrixAlgebra (matEq matEq_trans matEq_of_eq subst_matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n : PTm 1}

private theorem product_identity_rows (t : PeriodicAction M x p S n)
    {F : PTm 2} {k y : PTm 1}
    (rows : ∀ i, lt i k ∈ theory M x → matEq (inst2 F i y) p.e p.d one ∈ theory M x) :
    matEq (actionProduct F p.E p.e S p.d y k) p.e p.d one ∈ theory M x := by
  ipra_derive [eq := actionProduct_constant p.E p.e S rows,ord := t.source,u := t.unit]
  exact matEq_trans eq (orbitProduct_unit k ord.andE₁.andE₁.andE₁ u)

theorem monomial_zero (ord : orderData p.E p.e p.d p.D ∈ theory M x) (V : PTm 2)
    {A : PTm 3} {i q z : PTm 1}
    (h : ∀ j, lt j q ∈ theory M x → (inst3 A i j z ≐ zero) ∈ theory M x) :
    matEq (monomial V A p.E p.e p.d q i z) p.e p.d one ∈ theory M x := by
  apply product_identity_rows (identity_action ord)
  intro j hj
  ipra_derive [eq := h j hj]
  ipra_rw [seedFactor_at V A p.E p.e p.d i j z,eq] using [subst_matEq,subst_powerValue]
  exact powerValue_zero _ _ _ _

theorem PeriodicAction.orbitMonomial_zero (t : PeriodicAction M x p S n) (V : PTm 2)
    {A : PTm 3} {k q z : PTm 1}
    (h : ∀ i j, lt i k ∈ theory M x → lt j q ∈ theory M x → (inst3 A i j z ≐ zero) ∈ theory M x) :
    matEq (orbitMonomial V A p.E p.e S p.d q k z) p.e p.d one ∈ theory M x := by
  apply product_identity_rows t
  intro i hi
  ipra_derive [e := monomial_zero t.source V (A := A) (i := i) (q := q) (z := z)
    (fun j hj => h i j hi hj)]
  exact matEq_trans (matEq_of_eq (orbitRow_at V A p.E p.e p.d q i z)) e

#print axioms monomial_zero
#print axioms PeriodicAction.orbitMonomial_zero

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
