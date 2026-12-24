import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedCompression
import IPRADerivations.Foundations.GeneratedModels.BoxSumRows

/-! # Changing the parameter and the table bodies of a balanced witness -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory box_sum_eq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3} {H : PTm 2}

theorem OrbitWitness.transport {W : PTm 2} {C D : PTm 3} {y z : PTm 1}
    (h : OrbitWitness M x p S n q V A B v y)
    (seeds : ∀ j, lt j q ∈ theory M x → (inst2 W j z ≐ inst2 V j y) ∈ theory M x)
    (left : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
      (inst3 C i j z ≐ inst3 A i j y) ∈ theory M x)
    (right : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
      (inst3 D i j z ≐ inst3 B i j y) ∈ theory M x)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    OrbitWitness M x p S n q W C D v z := by
  constructor
  · ipra_derive [a := box_sum_eq left,b := box_sum_eq right,c := h.weight]
    exact a.eqTrans (c.eqTrans b.eqSymm)
  ipra_derive [ord,e := h.product,
    a := orbitMonomial_congr₂ p.E p.e S p.d seeds left,
    b := orbitMonomial_congr₂ p.E p.e S p.d seeds right]
  ipra_alg_expr ord.andE₁.andE₁ with [a,b,e]
  rw [a,b,e]

#print axioms OrbitWitness.transport

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
