import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransportIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerProduct

/-! # Transport the unit and scaled products on the domain of the projection -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul matEq_trans matEq_symm)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)
open RationalLevelBasis (cancel_scale)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {P X Y Z a : PTm 1}

structure UnitalTransport (M : PRAModel) (x : M.V) (p q : OrderProgram) (P : PTm 1) : Prop where
  source : orderData p.E p.e p.d p.D ∈ theory M x
  target : orderData q.E q.e q.d q.D ∈ theory M x
  integral : integerRect P q.d p.d ∈ theory M x
  unit : matEq (matMul P p.e q.d p.d one) q.e q.d one ∈ theory M x

theorem UnitalTransport.value (t : UnitalTransport M x p q P) (ix : integerRect X p.d one ∈ theory M x)
    (old : preservesAction p q P (matMul p.basis X p.d p.d one) ∈ theory M x) :
    integerRect (transportValue p q P X) q.d one ∈ theory M x ∧
      matEq (matMul (transportNum p q P) X q.d p.d one)
        (scaleMat (natCode (transportDen p q)) (transportValue p q P X) q.d one)
        q.d one ∈ theory M x :=
  transport_integral (p := p) (q := q) t.source t.target t.integral t.unit ix old

theorem UnitalTransport.value_unit (t : UnitalTransport M x p q P)
    (old : preservesAction p q P (matMul p.basis p.enlarged.e p.d p.d one) ∈ theory M x) :
    matEq (transportValue p q P p.enlarged.e) q.enlarged.e q.d one ∈ theory M x := by
  have ie := ipra_fact [op := t.source] =>
    (OrderProgram.enlarged_data (p := p) op).andE₂.andE₂.andE₁
  ipra_derive [op := t.source,oq := t.target,u := t.unit,h := (t.value ie old).2]
  apply cancel_scale (transport_positive (q := q) p oq)
  exact matEq_trans (matEq_symm h) (transport_unit (p := p) (q := q) op oq u)

theorem UnitalTransport.value_product (t : UnitalTransport M x p q P)
    (ix : integerRect X p.d one ∈ theory M x) (iy : integerRect Y p.d one ∈ theory M x)
    (iz : integerRect Z p.d one ∈ theory M x)
    (hx : preservesAction p q P (matMul p.basis X p.d p.d one) ∈ theory M x)
    (hy : preservesAction p q P (matMul p.basis Y p.d p.d one) ∈ theory M x)
    (hz : preservesAction p q P (matMul p.basis Z p.d p.d one) ∈ theory M x)
    (eq : matEq (algMul p.enlarged.E p.d X Y) (scaleMat a Z p.d one) p.d one ∈ theory M x) :
    matEq (algMul q.enlarged.E q.d (transportValue p q P X) (transportValue p q P Y))
      (scaleMat a (transportValue p q P Z) q.d one) q.d one ∈ theory M x := by
  ipra_derive [op := t.source,oq := t.target,hx,eq,
    dx := (t.value ix hx).2,dy := (t.value iy hy).2,dz := (t.value iz hz).2]
  exact divide_product (transport_positive (q := q) p oq)
    (transport_link (p := p) (q := q) op oq hx) dx dy dz eq

#print axioms UnitalTransport.value
#print axioms UnitalTransport.value_unit
#print axioms UnitalTransport.value_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
