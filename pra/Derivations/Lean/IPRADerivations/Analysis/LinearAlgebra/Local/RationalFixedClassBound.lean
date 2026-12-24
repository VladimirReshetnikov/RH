import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDifferenceFiber
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassImageLift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedClassReader
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRectangle

/-! # Count the fibers of the class difference using fixed classes -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {σ G : PTm 2}
variable {k r a b i j u v : PTm 1}

theorem ClassHom.fixed_cover (s : ClassHom M x p p k k σ) (ha : p.Active M x a) :
    let F := p.imageLift (p.difference k σ)
    ∃ i j, lt i (p.values (p.difference k σ)).card ∈ theory M x ∧ lt j (p.fixedCount σ) ∈ theory M x ∧
      (p.times k (inst2 F i (var 0)) (inst2 (p.fixedAt σ) j (var 0)) ≐ a) ∈ theory M x := by
  intro F
  obtain ⟨i,hi,eq⟩ := OrderProgram.imageLift_surj (G := p.difference k σ) s.source ha
  have hb := (OrderProgram.imageLift_spec s.source hi).1
  obtain ⟨u,hu,fix,prod⟩ := s.fixed_factor ha hb (ipra_fact [eq] => eq.eqSymm)
  obtain ⟨j,hj,w⟩ := s.fixed_surj hu fix
  have f := p.times_congr k (a := inst2 F i (var 0)) (b := inst2 F i (var 0))
    (by ipra_derive []; exact .eqRefl _) w
  exact ⟨i,j,hi,hj,ipra_fact [f,prod] => f.eqTrans prod⟩

theorem ClassHom.fixed_bound (s : ClassHom M x p p k k σ) :
    le p.classNumber ((p.values (p.difference k σ)).card * p.fixedCount σ) ∈ theory M x :=
  OrderProgram.le_grid (p := p) (k := k) (F := p.imageLift (p.difference k σ)) (G := p.fixedAt σ)
    s.source fun _ ha => s.fixed_cover ha

#print axioms ClassHom.fixed_cover
#print axioms ClassHom.fixed_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
