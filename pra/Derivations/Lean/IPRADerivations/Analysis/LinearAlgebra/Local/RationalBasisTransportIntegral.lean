import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransportUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransportIntertwining
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerMatrix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrder

/-! # Integral values of transport on the elements preserving the action -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {P X : PTm 1}

def preservesAction (p q : OrderProgram) (P X : PTm 1) :=
  matEq (matMul (regRep q.E q.d (matMul P X q.d p.d one)) P q.d q.d p.d)
    (matMul P (regRep p.E p.d X) q.d p.d p.d) q.d p.d

def transportValue (p q : OrderProgram) (P X : PTm 1) :=
  divideVector (matMul (transportNum p q P) X q.d p.d one) q.d (transportDen p q)

theorem transport_link {Γ : List (Fm PTm 1)} (op : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (oq : Γ ⊢[PRAAx] orderData q.E q.e q.d q.D)
    (old : Γ ⊢[PRAAx] preservesAction p q P (matMul p.basis X p.d p.d one)) :
    Γ ⊢[PRAAx] intertwines q.enlarged.E p.enlarged.E (transportNum p q P)
      q.d p.d (transportDen p q) X := by
  have pg := (OrderProgram.basis_data (p := q) oq).andE₂.andE₁
  have hc := (OrderProgram.chosen (p := q) oq).andE₂.andE₁
  exact transport_intertwining pg hc (transport_basis (q := q) p P oq)
    (OrderProgram.basis_change (p := p) X op)
    (OrderProgram.basis_change (p := q) (matMul (transportNum p q P) X q.d p.d one) oq) old

theorem transport_integral (op : orderData p.E p.e p.d p.D ∈ theory M x)
    (oq : orderData q.E q.e q.d q.D ∈ theory M x) (ip : integerRect P q.d p.d ∈ theory M x)
    (unit : matEq (matMul P p.e q.d p.d one) q.e q.d one ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x) (old : preservesAction p q P (matMul p.basis X p.d p.d one) ∈ theory M x) :
    integerRect (transportValue p q P X) q.d one ∈ theory M x ∧
      matEq (matMul (transportNum p q P) X q.d p.d one)
        (scaleMat (natCode (transportDen p q)) (transportValue p q P X) q.d one)
        q.d one ∈ theory M x := by
  have target := OrderProgram.enlarged_maximal (p := q) oq
  have src := ipra_fact [op] => OrderProgram.enlarged_data (p := p) op
  have hm := ipra_fact [oq] => transport_positive (q := q) p oq
  have iw := ipra_fact [op,oq,ip] => transport_integer (p := p) (q := q) op oq ip
  have u := ipra_fact [op,oq,unit] => transport_unit (p := p) (q := q) op oq unit
  have l := ipra_fact [op,oq,old] => transport_link (p := p) (q := q) op oq old
  have h := integral_image target.data (target.test _ hm) hm src iw u ix l
  apply mem_and_iff.mp
  ipra_derive [hm,iw,ix,h]
  exact divideVector_spec hm (integer_mul iw ix) h

#print axioms transport_link
#print axioms transport_integral

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
