import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicExtensionIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedOutput
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedUnitLabel

/-! # Equal tags and contracted class addresses determine the fixed class -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {S P I n A B r k i i' a b h m : PTm 1} {T : PTm 2} {W : PTm 3}

theorem CyclicInclusion.output_class (c : CyclicInclusion M x p q S P I n)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A B r)
    (u : UnitChoices M x p.enlarged (transportMatrix p p S) n h m T W)
    (hi : p.enlarged.Active M x i)
    (fi : (inst2 (cyclicClassAction p S k) i (var 0) ≐ i) ∈ theory M x)
    (hi' : p.enlarged.Active M x i')
    (fi' : (inst2 (cyclicClassAction p S k) i' (var 0) ≐ i') ∈ theory M x)
    (ha : lt a m ∈ theory M x) (hb : lt b m ∈ theory M x)
    (same : (inst2 (fixedUnitTag p.enlarged (transportMatrix p p S) n T) i (var 0) ≐
      inst2 (fixedUnitTag p.enlarged (transportMatrix p p S) n T) i' (var 0)) ∈ theory M x)
    (eq : (inst3 (matchedOutput p q S n I k T W) i a (var 0) ≐
      inst3 (matchedOutput p q S n I k T W) i' b (var 0)) ∈ theory M x) :
    (i ≐ i') ∈ theory M x := by
  have t := c.cyclic.descent.periodic
  have maximal := OrderProgram.enlarged_maximal (p := p) c.cyclic.generator.source
  have l := t.matched_class pres maximal f u hi fi ha
  have z := t.matched_class pres maximal f u hi' fi' hb
  have ref := p.enlarged.fixedTagRep_eq (cyclicClassAction p S k) same
  rw [matchedOutput_at,matchedOutput_at] at eq
  exact c.recover_address f pres hi hi' l.active z.active ref
    l.witness.integral l.witness.live z.witness.integral z.witness.live l.stable z.stable eq

#print axioms CyclicInclusion.output_class

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
