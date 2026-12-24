import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransportProduct

/-! # Lift an action defined everywhere to a matrix on enlarged orders -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {P X : PTm 1}

def transportMatrix (p q : OrderProgram) (P : PTm 1) :=
  divideMatrix (transportNum p q P) q.d p.d (transportDen p q)

theorem UnitalTransport.matrix (t : UnitalTransport M x p q P)
    (law : ∀ X, preservesAction p q P X ∈ theory M x) :
    let V := transportMatrix p q P
    integerRect V q.d p.d ∈ theory M x ∧
      matEq (transportNum p q P) (scaleMat (natCode (transportDen p q)) V q.d p.d)
        q.d p.d ∈ theory M x ∧
      matEq (matMul V p.enlarged.e q.d p.d one) q.enlarged.e q.d one ∈ theory M x ∧
      ∀ X, preservesAction p.enlarged q.enlarged V X ∈ theory M x := by
  have dst := OrderProgram.enlarged_maximal (p := q) t.target
  have src := ipra_fact [op := t.source] => OrderProgram.enlarged_data (p := p) op
  have hm := ipra_fact [oq := t.target] => transport_positive (q := q) p oq
  have iw := ipra_fact [op := t.source,oq := t.target,ip := t.integral] =>
    transport_integer (p := p) (q := q) op oq ip
  have unit := ipra_fact [op := t.source,oq := t.target,u := t.unit] =>
    transport_unit (p := p) (q := q) op oq u
  have link (X : PTm 1) := ipra_fact [op := t.source,oq := t.target,
      old := law (matMul p.basis X p.d p.d one)] =>
    transport_link (p := p) (q := q) op oq old
  obtain ⟨iv,eq⟩ := integral_matrix dst.data (dst.test _ hm) hm src iw unit (fun X _ => link X)
  refine ⟨iv,eq,?_,?_⟩
  · exact ipra_fact [eq,hm,unit] => divide_action_unit eq hm unit
  · intro X
    exact ipra_fact [hm,eq,l := link X] => divide_action_matrix hm l eq

#print axioms UnitalTransport.matrix

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
