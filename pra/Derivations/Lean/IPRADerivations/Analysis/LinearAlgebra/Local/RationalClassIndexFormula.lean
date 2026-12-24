import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRectangle
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetRepresentatives
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassCancellation

/-! # The index of the class image times its size is the target class number -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {k i j a b u : PTm 1} {q : OrderProgram} {G : PTm 2} {r v : PTm 1}

theorem ClassHom.index_formula (f : ClassHom M x p q k r G) :
    ((orbitQuotient p q G r).card * (p.values G).card ≐ q.classNumber) ∈ theory M x := by
  let d := orbitQuotient p q G r
  have cover := OrderProgram.le_grid (p := q) (F := d.decoder) (G := p.imageReader G)
    (N := d.card) (R := (p.values G).card) (k := r) f.target (fun _ ha => f.decompose ha)
  suffices bound : le (d.card * (p.values G).card) q.classNumber ∈ theory M x from
    ipra_fact [bound,cover] => le_antisymm bound cover
  refine OrderProgram.grid_le (p := q) (F := d.decoder) (G := p.imageReader G)
    f.target f.cod (fun _ hi => (f.representative hi).1) (fun _ hj => f.image_active hj) ?_
  intro i j u v hi hj hu hv eq
  have l := ipra_fact [a := f.product_label hi hj,b := f.product_label hu hv,e := d.label_congr eq] =>
    (a.eqSymm.eqTrans e).eqTrans b
  have e := q.times_congr r (ipra_fact [l] => congrInst2 d.decoder l.eqSymm (.eqRefl (var 0)))
    (u := inst2 (p.imageReader G) v (var 0)) (v := inst2 (p.imageReader G) v (var 0))
    (by ipra_derive []; exact .eqRefl _)
  have w := f.cod.cancel_left f.target (f.representative hi).1 (f.image_active hj) (f.image_active hv)
    (ipra_fact [eq,e] => eq.eqTrans e)
  exact ⟨l,OrderProgram.image_injective f.source hj hv w⟩

#print axioms ClassHom.index_formula

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
