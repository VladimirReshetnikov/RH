import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDifferenceProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassImageValues

/-! # Differences of an action lie in the kernel of an invariant map -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {σ G : PTm 2}
variable {k r a b i j u v : PTm 1}

theorem ClassHom.difference_kernel (g : ClassHom M x p q k r G) (s : ClassHom M x p p k k σ)
    (inv : ∀ {a}, p.Active M x a → (inst2 G (inst2 σ a (var 0)) (var 0) ≐
      inst2 G a (var 0)) ∈ theory M x)
    (ha : p.Active M x a) :
    (inst2 G (inst2 (p.difference k σ) a (var 0)) (var 0) ≐ q.principal) ∈ theory M x := by
  obtain ⟨hd,eq⟩ := s.difference_spec ha
  have hp : q.Active M x q.principal :=
    ipra_fact [ord := g.target] => (class_list ord (order_ideal ord)).andE₂.andE₁
  apply g.cod.cancel_left g.target (g.active ha) (g.active hd) hp
  ipra_derive [mul := g.mul ha hd,eq,f := inv ha,unit := g.cod.unit g.target (g.active ha)]
  exact ipra_chain [← mul,congrInst2 G eq (.eqRefl (var 0)),f,← unit]

theorem ClassHom.translate_difference (g : ClassHom M x p q k r G) (s : ClassHom M x p p k k σ)
    (inv : ∀ {a}, p.Active M x a → (inst2 G (inst2 σ a (var 0)) (var 0) ≐
      inst2 G a (var 0)) ∈ theory M x)
    (ha : p.Active M x a) (hj : lt j (p.values (p.difference k σ)).card ∈ theory M x) :
    (inst2 G (p.times k a (inst2 (p.imageReader (p.difference k σ)) j (var 0))) (var 0) ≐
      inst2 G a (var 0)) ∈ theory M x := by
  have m := g.mul ha (s.difference_hom.image_active hj)
  have v := g.difference_kernel s inv (ClassImage.at_index (d := p.values (p.difference k σ))
    g.source hj).1
  have e := q.times_congr r (a := inst2 G a (var 0)) (b := inst2 G a (var 0))
    (by ipra_derive []; exact .eqRefl _) v
  rw [OrderProgram.image_at] at m ⊢
  ipra_derive [m,e,unit := g.cod.unit g.target (g.active ha)]
  exact ipra_chain [m,e,unit]

#print axioms ClassHom.difference_kernel
#print axioms ClassHom.translate_difference

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
