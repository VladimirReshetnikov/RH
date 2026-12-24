import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassNumber
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagPullback

/-! # A reader for the distinct values of a class map -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {k i j a b u : PTm 1} {q : OrderProgram} {G : PTm 2} {r v : PTm 1}

def OrderProgram.imageReader (p : OrderProgram) (G : PTm 2) : PTm 2 :=
  pullTag G (p.values G).decoder

theorem OrderProgram.image_at (p : OrderProgram) (G : PTm 2) (i : PTm 1) :
    inst2 (p.imageReader G) i (var 0) = inst2 G ((p.values G).decode i) (var 0) := by
  rw [imageReader,pullTag_at,ClassImage.decoder_at]

theorem OrderProgram.image_read (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (G : PTm 2) (ha : p.Active M x a) :
    (inst2 (p.imageReader G) ((p.values G).label a) (var 0) ≐ inst2 G a (var 0)) ∈ theory M x := by
  rw [image_at]
  have hl := ClassImage.in_range (d := p.values G) ord ha
  obtain ⟨on,eq⟩ := ClassImage.at_index (d := p.values G) ord hl
  exact (OrderProgram.values_eq ord G on ha).mp eq

theorem OrderProgram.image_injective (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hi : lt i (p.values G).card ∈ theory M x) (hj : lt j (p.values G).card ∈ theory M x)
    (eq : (inst2 (p.imageReader G) i (var 0) ≐ inst2 (p.imageReader G) j (var 0)) ∈ theory M x) :
    (i ≐ j) ∈ theory M x := by
  rw [image_at,image_at] at eq
  obtain ⟨a,e⟩ := ClassImage.at_index (d := p.values G) ord hi
  obtain ⟨b,d⟩ := ClassImage.at_index (d := p.values G) ord hj
  have w := (OrderProgram.values_eq ord G a b).mpr eq
  exact ipra_fact [w,e,d] => (e.eqSymm.eqTrans w).eqTrans d

theorem ClassHom.image_active (f : ClassHom M x p q k r G)
    (hi : lt i (p.values G).card ∈ theory M x) :
    q.Active M x (inst2 (p.imageReader G) i (var 0)) := by
  rw [OrderProgram.image_at]
  exact f.active (ClassImage.at_index (d := p.values G) f.source hi).1

#print axioms OrderProgram.image_at
#print axioms OrderProgram.image_read
#print axioms OrderProgram.image_injective
#print axioms ClassHom.image_active

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
