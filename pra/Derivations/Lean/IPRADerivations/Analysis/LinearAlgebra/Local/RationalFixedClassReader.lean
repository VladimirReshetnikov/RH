import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedClasses
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassImageValues

/-! # Enumerating the fixed classes of an endomorphism

The image reader lists every active fixed address once. The label
of a fixed address supplies its index in this enumeration. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

abbrev OrderProgram.fixedAt (p : OrderProgram) (σ : PTm 2) : PTm 2 :=
  p.imageReader (p.fixedReader σ)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {σ : PTm 2} {k i a : PTm 1}

theorem ClassHom.fixedAt_spec (s : ClassHom M x p p k k σ)
    (hi : lt i (p.fixedCount σ) ∈ theory M x) :
    p.Active M x (inst2 (p.fixedAt σ) i (var 0)) ∧
    (inst2 σ (inst2 (p.fixedAt σ) i (var 0)) (var 0) ≐
      inst2 (p.fixedAt σ) i (var 0)) ∈ theory M x := by
  rw [OrderProgram.fixedAt,OrderProgram.image_at]
  exact s.fixedReader_spec (ClassImage.at_index (d := p.values (p.fixedReader σ)) s.source hi).1

theorem ClassHom.fixed_surj (s : ClassHom M x p p k k σ)
    (ha : p.Active M x a) (fix : (inst2 σ a (var 0) ≐ a) ∈ theory M x) :
    ∃ i, lt i (p.fixedCount σ) ∈ theory M x ∧
      (inst2 (p.fixedAt σ) i (var 0) ≐ a) ∈ theory M x := by
  let d := p.values (p.fixedReader σ)
  refine ⟨d.label a,ClassImage.in_range (d := d) s.source ha,?_⟩
  have read := OrderProgram.image_read s.source (p.fixedReader σ) ha
  exact ipra_fact [read,eq := p.fixedReader_of_eq fix] => read.eqTrans eq

#print axioms ClassHom.fixedAt_spec
#print axioms ClassHom.fixed_surj

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
