import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassImageValues
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassOrbitQuotient

/-! # Decomposing a class into a coset representative and an image value -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {k i j a b u : PTm 1} {q : OrderProgram} {G : PTm 2} {r v : PTm 1}

theorem ClassHom.representative (f : ClassHom M x p q k r G)
    (hi : lt i (orbitQuotient p q G r).card ∈ theory M x) :
    let d := orbitQuotient p q G r
    q.Active M x (inst2 d.decoder i (var 0)) ∧
      (d.label (inst2 d.decoder i (var 0)) ≐ i) ∈ theory M x := by
  intro d
  rw [ClassImage.decoder_at]
  exact ClassImage.at_index (d := d) f.target hi

theorem ClassHom.product_label (f : ClassHom M x p q k r G)
    (hi : lt i (orbitQuotient p q G r).card ∈ theory M x)
    (hj : lt j (p.values G).card ∈ theory M x) :
    let d := orbitQuotient p q G r
    (d.label (q.times r (inst2 d.decoder i (var 0)) (inst2 (p.imageReader G) j (var 0))) ≐ i) ∈ theory M x := by
  intro d
  obtain ⟨on,e⟩ := f.representative hi
  have a := f.cod.active f.target on (f.image_active hj)
  have u := (ClassImage.at_index (d := p.values G) f.source hj).1
  have t := (f.quotient_eq_iff a on).mpr
    ⟨_,u,by rw [OrderProgram.image_at]; ipra_derive []; exact .eqRefl _⟩
  exact ipra_fact [t,e] => t.eqTrans e

theorem ClassHom.decompose (f : ClassHom M x p q k r G) (ha : q.Active M x a) :
    let d := orbitQuotient p q G r
    ∃ i j, lt i d.card ∈ theory M x ∧ lt j (p.values G).card ∈ theory M x ∧
      (q.times r (inst2 d.decoder i (var 0)) (inst2 (p.imageReader G) j (var 0)) ≐ a) ∈ theory M x := by
  intro d
  have hi := ClassImage.in_range (d := d) f.target ha
  obtain ⟨on,e⟩ := f.representative hi
  obtain ⟨u,hu,t⟩ := (f.quotient_eq_iff ha on).mp (ipra_fact [e] => e.eqSymm)
  have hj := ClassImage.in_range (d := p.values G) f.source hu
  refine ⟨_,_,hi,hj,?_⟩
  have m := q.times_congr r (a := inst2 d.decoder (d.label a) (var 0))
    (b := inst2 d.decoder (d.label a) (var 0)) (by ipra_derive []; exact .eqRefl _)
    (OrderProgram.image_read f.source G hu)
  exact ipra_fact [m,t] => m.eqTrans t.eqSymm

#print axioms ClassHom.representative
#print axioms ClassHom.product_label
#print axioms ClassHom.decompose

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
