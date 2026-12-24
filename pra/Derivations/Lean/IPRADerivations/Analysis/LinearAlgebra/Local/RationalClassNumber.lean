import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomomorphism

/-! # Numbering the active ideal classes without repetitions -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {k i j a b u : PTm 1}

def OrderProgram.values (p : OrderProgram) (G : PTm 2) : ClassImage :=
  ⟨p.E,p.e,p.d,p.D,G,zero⟩

abbrev OrderProgram.classes (p : OrderProgram) := p.values (var 0)
abbrev OrderProgram.classNumber (p : OrderProgram) := p.classes.card

theorem ClassImage.at_index {d : ClassImage} (ord : orderData d.E d.e d.d d.D ∈ theory M x)
    (hi : lt i d.card ∈ theory M x) :
    d.Live M x (d.decode i) ∧ (d.label (d.decode i) ≐ i) ∈ theory M x :=
  mem_and_iff.mp (ipra_fact [ord,hi] => decode_spec (b := d) ord hi)

theorem ClassImage.in_range {d : ClassImage} (ord : orderData d.E d.e d.d d.D ∈ theory M x)
    (ha : d.Live M x a) :
    lt (d.label a) d.card ∈ theory M x :=
  ipra_fact [ord,ha] => label_lt (b := d) ord ha

theorem OrderProgram.values_eq (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (G : PTm 2) (ha : p.Active M x a) (hb : p.Active M x b) :
    ((p.values G).label a ≐ (p.values G).label b) ∈ theory M x ↔
      (inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x := by
  have t : (inst2 (zero : PTm 2) a (var 0) ≐ inst2 (zero : PTm 2) b (var 0)) ∈ theory M x := by
    simp only [inst2,ConciseIPRA.PTm.subst_zero]
    ipra_derive []
    exact .eqRefl (zero : PTm 1)
  rw [ClassImage.equal_tags (b := p.values G) ord ha hb]
  exact ⟨And.left,fun eq => ⟨eq,t⟩⟩

theorem OrderProgram.class_eq_iff (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ha : p.Active M x a) (hb : p.Active M x b) :
    (p.classes.label a ≐ p.classes.label b) ∈ theory M x ↔ (a ≐ b) ∈ theory M x := by
  simpa only [inst2,Syn.subst_var,Matrix.cons_val_zero] using
    OrderProgram.values_eq ord (var 0) ha hb

#print axioms ClassImage.at_index
#print axioms ClassImage.in_range
#print axioms OrderProgram.values_eq
#print axioms OrderProgram.class_eq_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
