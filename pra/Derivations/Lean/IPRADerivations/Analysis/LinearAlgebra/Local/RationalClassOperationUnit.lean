import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagLaws

/-! # The two unit laws of the label operation

The principal class fixes every input. For input zero the decoder
may choose a different address with the same label. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {a j : PTm 1} {P Q : PTm 3}

theorem read_label (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (hj : lt j b.card ∈ theory M x) :
    b.Live M x (b.decode j) ∧ (b.label (b.decode j) ≐ j) ∈ theory M x :=
  mem_and_iff.mp (ipra_fact [ord,hj] => decode_spec ord hj)

theorem TagLaws.operation_unit (h : b.TagLaws M x P Q)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) (hj : lt j b.card ∈ theory M x) :
    (inst3 (b.operation P Q) b.principal j (var 0) ≐ j) ∈ theory M x := by
  obtain ⟨on,eq⟩ := read_label ord hj
  exact ipra_fact [step := (h.unit on).label ord on,eq] => step.eqTrans eq

theorem TagLaws.operation_zero (h : b.TagLaws M x P Q)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) (ha : b.Live M x a) :
    (inst3 (b.operation P Q) a zero (var 0) ≐ b.label a) ∈ theory M x := by
  have hp := principal_live ord
  have pos : lt zero b.card ∈ theory M x := ipra_fact [ord] => card_pos ord
  obtain ⟨hz,eq⟩ := read_label ord pos
  have same : (b.label b.principal ≐ b.label (b.decode zero)) ∈ theory M x :=
    ipra_fact [ord,eq] => (label_principal ord).eqTrans eq.eqSymm
  have hit := h.swap hp ha ha (h.unit ha)
  exact (h.replace ha hp hz ha same hit).label ord ha

#print axioms read_label
#print axioms TagLaws.operation_unit
#print axioms TagLaws.operation_zero

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
