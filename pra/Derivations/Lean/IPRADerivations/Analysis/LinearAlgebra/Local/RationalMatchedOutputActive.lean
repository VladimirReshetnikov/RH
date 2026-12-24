import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicExtensionIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedOutput
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedUnitLabel

/-! # Every matched output represents an active class in the lower order -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {S P I n A B r k i i' a b h m : PTm 1} {T : PTm 2} {W : PTm 3}

theorem CyclicInclusion.output_active (c : CyclicInclusion M x p q S P I n)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A B r)
    (u : UnitChoices M x p.enlarged (transportMatrix p p S) n h m T W)
    (hi : p.enlarged.Active M x i)
    (fi : (inst2 (cyclicClassAction p S k) i (var 0) ≐ i) ∈ theory M x) (ha : lt a m ∈ theory M x) :
    q.enlarged.Active M x (inst3 (matchedOutput p q S n I k T W) i a (var 0)) := by
  have t := c.cyclic.descent.periodic
  have maximal := OrderProgram.enlarged_maximal (p := p) c.cyclic.generator.source
  have l := t.matched_class pres maximal f u hi fi ha
  have src := pres.reference_full (p := p.enlarged) t.source hi l.active
  rw [matchedOutput_at]
  apply c.contract_active
  ipra_derive [ord := t.source,src,ig := l.witness.integral,lg := l.witness.live]
  exact multiplied_full ord src ig lg

#print axioms CyclicInclusion.output_active

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
