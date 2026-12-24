import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassOrbitMinimum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomomorphism

/-! # The least member of a class coset respects multiplication -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1} {G : PTm 2} {a b u v : PTm 1}

private theorem orbit_step_le (f : ClassHom M x p q k r G) (ha : q.Active M x a)
    (hi : p.Active M x i) :
    le (inst2 (orbitReader p q G r) a (var 0))
      (inst2 (orbitReader p q G r) (q.times r a (inst2 G i (var 0))) (var 0)) ∈ theory M x := by
  obtain ⟨j,hj,eq⟩ := orbit_attained f.source q G r (q.times r a (inst2 G i (var 0)))
  have le := orbit_le f.source q G r a (f.dom.active f.source hi hj)
  ipra_derive [le,eq,m := f.translate ha hi hj]
  exact le_congr (.eqRefl _) (eq.eqTrans m).eqSymm le

theorem ClassHom.orbit_step (f : ClassHom M x p q k r G) (ha : q.Active M x a)
    (hi : p.Active M x i) :
    (inst2 (orbitReader p q G r) a (var 0) ≐
      inst2 (orbitReader p q G r) (q.times r a (inst2 G i (var 0))) (var 0)) ∈ theory M x := by
  obtain ⟨j,hj,inv⟩ := f.dom.inverse f.source hi
  have e := ipra_fact [inv,u := f.unit] => (congrInst2 G inv (.eqRefl _)).eqTrans u
  have eq := q.times_congr r (a := a) (b := a) (by ipra_derive []; exact .eqRefl _) e
  have back := ipra_fact [m := f.translate ha hi hj,eq,u := f.cod.unit f.target ha] =>
    (m.eqTrans eq).eqTrans u
  have l := orbit_step_le f ha hi
  have s := orbit_step_le f (f.cod.active f.target ha (f.active hi)) hj
  ipra_derive [l,s,back]
  exact le_antisymm l (le_congr (.eqRefl _) (congrInst2 (orbitReader p q G r) back (.eqRefl _)) s)

private theorem orbit_reduce (f : ClassHom M x p q k r G) (hu : q.Active M x u)
    (ha : q.Active M x a) :
    (inst2 (orbitReader p q G r) (q.times r u a) (var 0) ≐
      inst2 (orbitReader p q G r) (q.times r u (inst2 (orbitReader p q G r) a (var 0))) (var 0)) ∈ theory M x := by
  obtain ⟨i,hi,eq⟩ := orbit_attained f.source q G r a
  have e := q.times_congr r (a := u) (b := u) (by ipra_derive []; exact .eqRefl _) eq
  have g := f.orbit_step (f.cod.active f.target hu ha) hi
  ipra_derive [g,e,m := f.cod.assoc f.target hu ha (f.active hi)]
  exact g.eqTrans (congrInst2 (orbitReader p q G r) (m.eqTrans e.eqSymm) (.eqRefl _))

theorem ClassHom.orbit_congruence (f : ClassHom M x p q k r G) :
    ClassImage.TagCongruence M x q.E q.e q.d q.D r (orbitReader p q G r) := by
  intro u a b hu ha hb eq
  have m := q.times_congr r (a := u) (b := u) (by ipra_derive []; exact .eqRefl _) eq
  ipra_derive [l := orbit_reduce f hu ha,g := orbit_reduce f hu hb,m]
  exact ipra_chain [l,congrInst2 (orbitReader p q G r) m (.eqRefl _),← g]

#print axioms ClassHom.orbit_step
#print axioms ClassHom.orbit_congruence

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
