import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInvariantNormImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomomorphism
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicRelativeNorm

/-! # An invariant element norm is invariant on active ideal classes -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2}
variable {n m S P X Y A J i k : PTm 1}

theorem PeriodicAction.norm_address (t : PeriodicAction M x p S n)
    (h : RelativeNorm M x p q ν m) (f : ActionInvariant M x p q S ν)
    (c : ClassPresentations M x p.E p.e p.d p.D k) (hi : p.Active M x i) :
    let σ := normReader p p (actionReader S p.d) one k
    let G := normReader p q ν m k
    (inst2 G (inst2 σ i (var 0)) (var 0) ≐ inst2 G i (var 0)) ∈ theory M x := by
  obtain ⟨g,e⟩ := h.canonical c hi
  have a := t.norm_image g.source
  have l := a.address t.relativeNorm c hi e
  have v := t.transport_image h f g
  have w := v.address h c (t.relativeNorm.active c hi) (ipra_fact [l] => l.eqSymm)
  intro σ G
  simp only [G,σ,normReader_at]
  exact w

theorem CyclicDescent.norm_address (h : CyclicDescent M x p q S P n)
    (c : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (hi : p.enlarged.Active M x i) :
    let σ := normReader p.enlarged p.enlarged (actionReader S p.d) one k
    let G := normReader p.enlarged q.enlarged (cyclicReader p q S P n) n k
    (inst2 G (inst2 σ i (var 0)) (var 0) ≐ inst2 G i (var 0)) ∈ theory M x :=
  h.periodic.norm_address h.relativeNorm h.action_invariant c hi

#print axioms PeriodicAction.norm_address
#print axioms CyclicDescent.norm_address

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
