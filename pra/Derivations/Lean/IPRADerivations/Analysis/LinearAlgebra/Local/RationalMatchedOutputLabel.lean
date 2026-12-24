import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicExtensionIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedOutput
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedUnitLabel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalContractedWitnessRelation

/-! # Change of generator recovers the unit label above a single class -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {S P I n A B r k i i' a b h m : PTm 1} {T : PTm 2} {W : PTm 3}

theorem CyclicInclusion.output_label (c : CyclicInclusion M x p q S P I n)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A B r)
    (u : UnitChoices M x p.enlarged (transportMatrix p p S) n h m T W)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (hi : p.enlarged.Active M x i)
    (fi : (inst2 (cyclicClassAction p S k) i (var 0) ≐ i) ∈ theory M x)
    (ha : lt a m ∈ theory M x) (hb : lt b m ∈ theory M x)
    (eq : (inst3 (matchedOutput p q S n I k T W) i a (var 0) ≐
      inst3 (matchedOutput p q S n I k T W) i b (var 0)) ∈ theory M x) :
    (a ≐ b) ∈ theory M x := by
  have t := c.cyclic.descent.periodic
  have maximal := OrderProgram.enlarged_maximal (p := p) c.cyclic.generator.source
  have l := t.matched_class pres maximal f u hi fi ha
  have z := t.matched_class pres maximal f u hi fi hb
  have src := pres.reference_full (p := p.enlarged) t.source hi l.active
  rw [matchedOutput_at,matchedOutput_at] at eq
  have rel := c.contracted_relation f orig src l.witness z.witness l.stable z.stable eq
  obtain ⟨_,_,iη,iθ,tags⟩ := t.fixed_tag_pair T pres hi fi maximal
  apply u.separate iη iθ tags ha hb
  rw [matchedUnitReader_at,matchedUnitReader_at] at rel
  exact rel

#print axioms CyclicInclusion.output_label

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
