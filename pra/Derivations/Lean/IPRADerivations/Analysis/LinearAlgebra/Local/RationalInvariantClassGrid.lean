import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDifferenceKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassImageLift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRectangle

/-! # Count disjoint translates of the image of the difference map -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {σ G : PTm 2}
variable {k r a b i j u v : PTm 1}

theorem ClassHom.invariant_grid (g : ClassHom M x p q k r G) (s : ClassHom M x p p k k σ)
    (inv : ∀ {a}, p.Active M x a → (inst2 G (inst2 σ a (var 0)) (var 0) ≐
      inst2 G a (var 0)) ∈ theory M x) :
    le ((p.values G).card * (p.values (p.difference k σ)).card) p.classNumber ∈ theory M x := by
  have live := fun i (hi : lt i (p.values G).card ∈ theory M x) =>
    (OrderProgram.imageLift_spec g.source hi).1
  refine OrderProgram.grid_le (p := p) (F := p.imageLift G) (G := p.imageReader (p.difference k σ))
    g.source g.dom live (fun _ hj => s.difference_hom.image_active hj) ?_
  intro i j u v hi hj hu hv eq
  have left := g.translate_difference s inv (live i hi) hj
  have right := g.translate_difference s inv (live u hu) hv
  have e := ipra_fact [left,right,eq] =>
    ipra_chain [← left,congrInst2 G eq (.eqRefl (var 0)),right]
  have l := ipra_fact [e,f := (OrderProgram.imageLift_spec g.source hi).2,
      w := (OrderProgram.imageLift_spec g.source hu).2] => ipra_chain [← f,e,w]
  have row := OrderProgram.image_injective g.source hi hu l
  have d := p.times_congr k (u := inst2 (p.imageReader (p.difference k σ)) v (var 0))
    (v := inst2 (p.imageReader (p.difference k σ)) v (var 0))
    (ipra_fact [row] => congrInst2 (p.imageLift G) row.eqSymm (.eqRefl (var 0)))
    (by ipra_derive []; exact .eqRefl _)
  have w := g.dom.cancel_left g.source (live i hi) (s.difference_hom.image_active hj)
    (s.difference_hom.image_active hv) (ipra_fact [eq,d] => eq.eqTrans d)
  exact ⟨row,OrderProgram.image_injective g.source hj hv w⟩

#print axioms ClassHom.invariant_grid

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
