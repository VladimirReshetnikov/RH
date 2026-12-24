import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomomorphism
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassInverse

/-! # Solving and cancelling a class translation -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {k i j a b u : PTm 1}

theorem ClassPresentations.divide (c : ClassPresentations M x p.E p.e p.d p.D k)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (ha : p.Active M x a) (hb : p.Active M x b) :
    ∃ u, p.Active M x u ∧ (p.times k a u ≐ b) ∈ theory M x := by
  obtain ⟨i,hi,inv⟩ := c.inverse ord ha
  have e := p.times_congr k inv (a := p.times k a i) (u := b) (v := b)
    (by ipra_derive []; exact .eqRefl _)
  have hp := ipra_fact [ord] => (class_list ord (order_ideal ord)).andE₂.andE₁
  refine ⟨_,c.active ord hi hb,?_⟩
  ipra_derive [w := c.assoc ord ha hi hb,e,s := c.comm ord hp hb,t := c.unit ord hb]
  exact ipra_chain [← w,e,s,t]

theorem ClassPresentations.cancel_left (c : ClassPresentations M x p.E p.e p.d p.D k)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (hu : p.Active M x u)
    (ha : p.Active M x a) (hb : p.Active M x b)
    (eq : (p.times k u a ≐ p.times k u b) ∈ theory M x) :
    (a ≐ b) ∈ theory M x := by
  obtain ⟨i,hi,inv⟩ := c.inverse ord hu
  have recover (v : PTm 1) (hv : p.Active M x v) :
      (p.times k (p.times k u v) i ≐ v) ∈ theory M x := by
    have m := p.times_congr k (c.comm ord hu hv) (u := i) (v := i)
      (by ipra_derive []; exact .eqRefl _)
    have w := p.times_congr k (a := v) (b := v) (by ipra_derive []; exact .eqRefl _) inv
    ipra_derive [m,w,f := c.assoc ord hv hu hi,g := c.unit ord hv]
    exact ipra_chain [m,f,w,g]
  have h := p.times_congr k eq (u := i) (v := i) (by ipra_derive []; exact .eqRefl _)
  exact ipra_fact [h,l := recover a ha,r := recover b hb] => (l.eqSymm.eqTrans h).eqTrans r

#print axioms ClassPresentations.divide
#print axioms ClassPresentations.cancel_left

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
