import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedAddressUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedTagRepresentative

/-! # Matching fixed classes by the tags of their computed units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n k i : PTm 1}
variable {T : PTm 2} {h : PTm 1}

def fixedUnitTag (p : OrderProgram) (S n : PTm 1) (T : PTm 2) : PTm 2 :=
  inst2 T (inst2 (fixedUnitReader p S n) (var 0) (var 1)) (var 1)

theorem fixedUnitTag_at (p : OrderProgram) (S n : PTm 1) (T : PTm 2) (i : PTm 1) :
    inst2 (fixedUnitTag p S n T) i (var 0) = inst2 T (inst2 (fixedUnitReader p S n) i (var 0)) (var 0) := by
  change Syn.subst ![i,var 0] (fixedUnitTag p S n T) = _
  simp only [fixedUnitTag,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem PeriodicAction.fixed_tag_bound (t : PeriodicAction M x p S n)
    (c : ClassPresentations M x p.E p.e p.d p.D k)
    (hi : p.Active M x i)
    (fix : (inst2 (normReader p p (actionReader S p.d) one k) i (var 0) ≐ i) ∈ theory M x)
    (maximal : p.Maximal M x)
    (bound : ∀ {η}, FixedUnit M x p S η → lt (inst2 T η (var 0)) h ∈ theory M x) :
    lt (inst2 (fixedUnitTag p S n T) i (var 0)) h ∈ theory M x := by
  rw [fixedUnitTag_at]
  exact bound (t.fixed_address_unit c hi fix maximal)

theorem PeriodicAction.fixed_tag_pair (T : PTm 2) (t : PeriodicAction M x p S n)
    (c : ClassPresentations M x p.E p.e p.d p.D k)
    (hi : p.Active M x i)
    (fix : (inst2 (normReader p p (actionReader S p.d) one k) i (var 0) ≐ i) ∈ theory M x)
    (maximal : p.Maximal M x) :
    let σ := normReader p p (actionReader S p.d) one k
    let j := inst2 (p.fixedTagRep σ (fixedUnitTag p S n T)) i (var 0)
    let η := inst2 (fixedUnitReader p S n) i (var 0)
    let θ := inst2 (fixedUnitReader p S n) j (var 0)
    p.Active M x j ∧ (inst2 σ j (var 0) ≐ j) ∈ theory M x ∧
      FixedUnit M x p S η ∧ FixedUnit M x p S θ ∧
      (inst2 T θ (var 0) ≐ inst2 T η (var 0)) ∈ theory M x := by
  obtain ⟨hj,fj,eq⟩ := OrderProgram.fixedTagRep_spec (fixedUnitTag p S n T) hi fix
  rw [fixedUnitTag_at,fixedUnitTag_at] at eq
  exact ⟨hj,fj,t.fixed_address_unit c hi fix maximal,t.fixed_address_unit c hj fj maximal,eq⟩

#print axioms fixedUnitTag_at
#print axioms PeriodicAction.fixed_tag_bound
#print axioms PeriodicAction.fixed_tag_pair

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
