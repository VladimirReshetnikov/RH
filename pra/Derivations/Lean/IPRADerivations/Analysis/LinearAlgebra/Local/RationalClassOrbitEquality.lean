import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassOrbitCongruence

/-! # Equality of minimum representatives detects image cosets

When a and b reach the same minimum by i and j, translating by
the inverse of i expresses a as the translate of b by j·i⁻¹. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {k r a b : PTm 1} {G : PTm 2}

theorem ClassHom.orbit_eq_iff (f : ClassHom M x p q k r G)
    (ha : q.Active M x a) (hb : q.Active M x b) :
    (inst2 (orbitReader p q G r) a (var 0) ≐
      inst2 (orbitReader p q G r) b (var 0)) ∈ theory M x ↔
    ∃ i, p.Active M x i ∧ (a ≐ q.times r b (inst2 G i (var 0))) ∈ theory M x := by
  constructor
  · intro eq
    obtain ⟨i,hi,ei⟩ := orbit_attained f.source q G r a
    obtain ⟨j,hj,ej⟩ := orbit_attained f.source q G r b
    obtain ⟨l,hl,inv⟩ := f.dom.inverse f.source hi
    refine ⟨p.times k j l,f.dom.active f.source hj hl,?_⟩
    have ab := ipra_fact [ei,eq,ej] => (ei.eqSymm.eqTrans eq).eqTrans ej
    have step := q.times_congr r (u := inst2 G l (var 0)) (v := inst2 G l (var 0))
      ab (by ipra_derive []; exact .eqRefl _)
    have e := ipra_fact [inv,u := f.unit] => (congrInst2 G inv (.eqRefl _)).eqTrans u
    have undo := q.times_congr r (a := a) (b := a) (by ipra_derive []; exact .eqRefl _) e
    ipra_derive [unit := f.cod.unit f.target ha,undo,g := f.translate ha hi hl,step,
      h := f.translate hb hj hl]
    exact ipra_chain [← unit,← undo,← g,step,h]
  · rintro ⟨i,hi,eq⟩
    ipra_derive [eq,step := f.orbit_step hb hi]
    exact (congrInst2 (orbitReader p q G r) eq (.eqRefl _)).eqTrans step.eqSymm

theorem ClassHom.orbit_unit_iff (f : ClassHom M x p q k r G) (ha : q.Active M x a) :
    (inst2 (orbitReader p q G r) a (var 0) ≐
      inst2 (orbitReader p q G r) q.principal (var 0)) ∈ theory M x ↔
    ∃ i, p.Active M x i ∧ (a ≐ inst2 G i (var 0)) ∈ theory M x := by
  have hp : q.Active M x q.principal :=
    ipra_fact [ord := f.target] => (class_list ord (order_ideal ord)).andE₂.andE₁
  have unit {i : PTm 1} (hi : p.Active M x i) :
      (q.times r q.principal (inst2 G i (var 0)) ≐ inst2 G i (var 0)) ∈ theory M x :=
    ipra_fact [c := f.cod.comm f.target hp (f.active hi),u := f.cod.unit f.target (f.active hi)] =>
      c.eqTrans u
  rw [f.orbit_eq_iff ha hp]
  constructor
  · rintro ⟨i,hi,eq⟩
    exact ⟨i,hi,ipra_fact [eq,u := unit hi] => eq.eqTrans u⟩
  · rintro ⟨i,hi,eq⟩
    exact ⟨i,hi,ipra_fact [eq,u := unit hi] => eq.eqTrans u.eqSymm⟩

#print axioms ClassHom.orbit_eq_iff
#print axioms ClassHom.orbit_unit_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
