import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedUnitReader
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionNormImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomomorphism

/-! # Evaluate the unit program at a fixed class address -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n k i : PTm 1}

theorem PeriodicAction.fixed_class_basis (t : PeriodicAction M x p S n)
    (c : ClassPresentations M x p.E p.e p.d p.D k)
    (hi : p.Active M x i)
    (fix : (inst2 (normReader p p (actionReader S p.d) one k) i (var 0) ≐ i) ∈ theory M x) :
    let L := classBasis p.d p.D i
    fullIdeal p.E L p.d ∈ theory M x ∧
      (classIndex p.E p.e p.d p.D L ≐ classIndex p.E p.e p.d p.D (actionIdeal p S n L))
        ∈ theory M x := by
  have a := ipra_fact [ord := t.source,hi] => (class_entry ord hi).andE₂.andE₁
  have eq := ipra_fact [hi] => (classBit_spec hi).andE₂
  have read := (t.norm_image a).address t.relativeNorm c hi eq
  rw [normReader_at] at fix
  exact ⟨a,ipra_fact [eq,read,fix] => eq.eqTrans (fix.eqSymm.eqTrans read)⟩

theorem PeriodicAction.fixed_address_unit (t : PeriodicAction M x p S n)
    (c : ClassPresentations M x p.E p.e p.d p.D k)
    (hi : p.Active M x i)
    (fix : (inst2 (normReader p p (actionReader S p.d) one k) i (var 0) ≐ i) ∈ theory M x)
    (maximal : p.Maximal M x) :
    FixedUnit M x p S (inst2 (fixedUnitReader p S n) i (var 0)) := by
  rw [fixedUnitReader_at]
  obtain ⟨a,eq⟩ := t.fixed_class_basis c hi fix
  exact (t.fixed_unit a eq maximal).1

#print axioms PeriodicAction.fixed_class_basis
#print axioms PeriodicAction.fixed_address_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
