import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicNormProgram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductStep
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransportProduct

/-! # Integral projections of full cyclic products -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul identityMat)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P n X Y Z a : PTm 1}

/-- Data for descent of cyclic products. Only fixed elements need the two projection laws. -/
structure CyclicDescent (M : PRAModel) (x : M.V) (p q : OrderProgram) (S P n : PTm 1) : Prop where
  projection : UnitalTransport M x p q P
  positive : le one n ∈ theory M x
  dimension : (p.d ≐ n * q.d) ∈ theory M x
  integral : integerRect S p.d p.d ∈ theory M x
  unit : matEq (matMul S p.enlarged.e p.d p.d one) p.enlarged.e p.d one ∈ theory M x
  action : respects p.enlarged.E S p.d ∈ theory M x
  period : matEq (power S p.d n) (identityMat p.d) p.d p.d ∈ theory M x
  projects : ∀ {X}, integerRect X p.d one ∈ theory M x →
    matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
    preservesAction p q P (matMul p.basis X p.d p.d one) ∈ theory M x
  norm_power : ∀ {X}, integerRect X p.d one ∈ theory M x →
    matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
    (norm p.E p.d (matMul p.basis X p.d p.d one) ≐
      pw (norm q.E q.d (matMul P (matMul p.basis X p.d p.d one) q.d p.d one)) n) ∈ theory M x

theorem CyclicDescent.source (h : CyclicDescent M x p q S P n) :
    orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x :=
  ipra_fact [op := h.projection.source] => OrderProgram.enlarged_data (p := p) op

theorem CyclicDescent.product (h : CyclicDescent M x p q S P n) (ix : integerRect X p.d one ∈ theory M x) :
    let U := orbitProduct p.enlarged.E p.enlarged.e S p.d X n
    integerRect U p.d one ∈ theory M x ∧
      matEq (matMul S U p.d p.d one) U p.d one ∈ theory M x := by
  constructor
  · ipra_derive [ord := h.source,is' := h.integral,ix]
    exact orbitProduct_integer n ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ is' ix
  · ipra_derive [ord := h.source,act := h.action,u := h.unit,per := h.period]
    exact orbitProduct_fixed X ord.andE₁.andE₁ act u per

theorem CyclicDescent.value (h : CyclicDescent M x p q S P n) (ix : integerRect X p.d one ∈ theory M x) :
    let U := orbitProduct p.enlarged.E p.enlarged.e S p.d X n
    integerRect (cyclicValue p q S P n X) q.d one ∈ theory M x ∧
      matEq (matMul (transportNum p q P) U q.d p.d one)
        (scaleMat (natCode (transportDen p q)) (cyclicValue p q S P n X) q.d one)
          q.d one ∈ theory M x := by
  obtain ⟨iu,fix⟩ := h.product ix
  exact h.projection.value iu (h.projects iu fix)

#print axioms CyclicDescent.source
#print axioms CyclicDescent.product
#print axioms CyclicDescent.value

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
