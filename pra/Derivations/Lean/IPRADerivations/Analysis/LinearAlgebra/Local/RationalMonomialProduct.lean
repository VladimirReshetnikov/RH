import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdentityAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitPowerValue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomial
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductMultiply
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitActionProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductCongruence

/-! # Products of monomials and addition of exponents -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct (actionProduct_mul actionProduct_congr)
open RationalMatrixAlgebra (matEq subst_matEq matEq_of_eq)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {A B C : PTm 3}
  {q i j z : PTm 1}

theorem monomial_unit (ord : orderData p.E p.e p.d p.D ∈ theory M x) (A : PTm 3) (i : PTm 1)
    (seeds : ∀ k, lt k q ∈ theory M x → UnitColumn M x p (inst2 V k z)) :
    UnitColumn M x p (monomial V A p.E p.e p.d q i z) := by
  apply (identity_action ord).unit_product
  intro k hk
  apply UnitColumn.of_code ((seeds k hk).power ord (inst3 A i k z))
  ipra_derive []
  exact seedFactor_at _ _ _ _ _ _ _ _

theorem monomial_congr₂ (E e d : PTm 1) {V W : PTm 2} {A B : PTm 3} {i l q y z : PTm 1}
    (hv : ∀ j, lt j q ∈ theory M x → (inst2 V j y ≐ inst2 W j z) ∈ theory M x)
    (h : ∀ j, lt j q ∈ theory M x → (inst3 A i j y ≐ inst3 B l j z) ∈ theory M x) :
    matEq (monomial V A E e d q i y) (monomial W B E e d q l z) d one ∈ theory M x := by
  apply actionProduct_congr
  intro j hj
  ipra_derive [seed := hv j hj,exponent := h j hj]
  ipra_rw [seedFactor_at V A E e d i j y,seedFactor_at W B E e d l j z,seed,exponent]
    using [subst_matEq,subst_powerValue]
  exact matEq_of_eq (.eqRefl _)

theorem monomial_congr (E e d : PTm 1) (V : PTm 2)
    (h : ∀ k, lt k q ∈ theory M x → (inst3 A i k z ≐ inst3 B j k z) ∈ theory M x) :
    matEq (monomial V A E e d q i z) (monomial V B E e d q j z) d one ∈ theory M x := by
  refine monomial_congr₂ E e d (V := V) (W := V) ?_ h
  intro j _
  ipra_derive []
  exact .eqRefl _

theorem monomial_mul (ord : orderData p.E p.e p.d p.D ∈ theory M x) (V : PTm 2)
    (h : ∀ k, lt k q ∈ theory M x →
      (inst3 C i k z ≐ inst3 A i k z + inst3 B i k z) ∈ theory M x) :
    matEq (monomial V C p.E p.e p.d q i z)
      (algMul p.E p.d (monomial V A p.E p.e p.d q i z) (monomial V B p.E p.e p.d q i z))
      p.d one ∈ theory M x := by
  have comm := ipra_fact [ord] => ord.andE₁.andE₁
  apply actionProduct_mul comm (identity_action ord).action
  intro k hk
  ipra_derive [comm,eq := h k hk]
  ipra_rw [seedFactor_at V C p.E p.e p.d i k z,seedFactor_at V A p.E p.e p.d i k z,
    seedFactor_at V B p.E p.e p.d i k z,eq] using [subst_matEq,subst_algMul,subst_powerValue]
  exact matEq_of_eq (power_code_mul (inst2 V k z) (inst3 A i k z) (inst3 B i k z) comm.andE₁).eqSymm

#print axioms monomial_unit
#print axioms monomial_congr₂
#print axioms monomial_congr
#print axioms monomial_mul

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
