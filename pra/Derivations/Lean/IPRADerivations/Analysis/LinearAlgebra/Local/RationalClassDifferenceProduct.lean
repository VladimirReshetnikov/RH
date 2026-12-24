import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDifference
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassCancellation

/-! # Multiplicativity of the class difference

After multiplication by ab, both D(ab) and D(a)D(b) give σ(ab).
Cancellation then identifies the two active classes. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {k a b u v : PTm 1} {σ : PTm 2}

theorem ClassPresentations.interchange (c : ClassPresentations M x p.E p.e p.d p.D k)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ha : p.Active M x a) (hb : p.Active M x b) (hu : p.Active M x u) (hv : p.Active M x v) :
    (p.times k (p.times k a b) (p.times k u v) ≐
      p.times k (p.times k a u) (p.times k b v)) ∈ theory M x := by
  have swap := p.times_congr k (c.comm ord hb hu) (u := v) (v := v)
    (by ipra_derive []; exact .eqRefl _)
  have mid := ipra_fact [l := c.assoc ord hb hu hv,swap,r := c.assoc ord hu hb hv] =>
    (l.eqSymm.eqTrans swap).eqTrans r
  have step := p.times_congr k (a := a) (b := a) (by ipra_derive []; exact .eqRefl _) mid
  ipra_derive [l := c.assoc ord ha hb (c.active ord hu hv),step,
    r := c.assoc ord ha hu (c.active ord hb hv)]
  exact ipra_chain [l,step,← r]

theorem ClassHom.difference_mul (s : ClassHom M x p p k k σ)
    (ha : p.Active M x a) (hb : p.Active M x b) :
    (inst2 (p.difference k σ) (p.times k a b) (var 0) ≐
      p.times k (inst2 (p.difference k σ) a (var 0)) (inst2 (p.difference k σ) b (var 0))) ∈
        theory M x := by
  obtain ⟨hu,eu⟩ := s.difference_spec ha
  obtain ⟨hv,ev⟩ := s.difference_spec hb
  have hab := s.dom.active s.source ha hb
  obtain ⟨hw,ew⟩ := s.difference_spec hab
  refine s.dom.cancel_left s.source hab hw (s.dom.active s.source hu hv) ?_
  ipra_derive [ew,m := s.mul ha hb,t := p.times_congr k eu ev,
    r := s.dom.interchange s.source ha hb hu hv]
  exact ipra_chain [ew,m,← t,← r]

theorem ClassHom.difference_of_fixed (s : ClassHom M x p p k k σ) (ha : p.Active M x a)
    (fix : (inst2 σ a (var 0) ≐ a) ∈ theory M x) :
    (inst2 (p.difference k σ) a (var 0) ≐ p.principal) ∈ theory M x := by
  obtain ⟨hu,eu⟩ := s.difference_spec ha
  have hp : p.Active M x p.principal :=
    ipra_fact [ord := s.source] => (class_list ord (order_ideal ord)).andE₂.andE₁
  refine s.dom.cancel_left s.source ha hu hp ?_
  ipra_derive [eu,fix,e := s.dom.unit s.source ha]
  exact ipra_chain [eu,fix,← e]

theorem ClassHom.difference_hom (s : ClassHom M x p p k k σ) :
    ClassHom M x p p k k (p.difference k σ) := by
  have hp : p.Active M x p.principal :=
    ipra_fact [ord := s.source] => (class_list ord (order_ideal ord)).andE₂.andE₁
  exact ⟨s.source,s.target,s.dom,s.cod,fun {_} ha => (s.difference_spec ha).1,
    s.difference_of_fixed hp s.unit,fun {_ _} ha hb => s.difference_mul ha hb⟩

#print axioms ClassPresentations.interchange
#print axioms ClassHom.difference_mul
#print axioms ClassHom.difference_of_fixed
#print axioms ClassHom.difference_hom

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
