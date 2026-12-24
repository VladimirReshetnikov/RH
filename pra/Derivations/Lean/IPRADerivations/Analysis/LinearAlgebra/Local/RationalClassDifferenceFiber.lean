import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDifferenceProduct

/-! # Fibers of the class difference

Two active classes have the same difference exactly when they differ
by a fixed class. Division gives the fixed factor explicitly. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {k a b : PTm 1} {σ : PTm 2}

theorem ClassHom.difference_one_iff (s : ClassHom M x p p k k σ) (ha : p.Active M x a) :
    (inst2 (p.difference k σ) a (var 0) ≐ p.principal) ∈ theory M x ↔
      (inst2 σ a (var 0) ≐ a) ∈ theory M x := by
  refine ⟨?_,s.difference_of_fixed ha⟩
  intro eq
  have e := p.times_congr k (a := a) (b := a) (by ipra_derive []; exact .eqRefl _) eq
  ipra_derive [spec := (s.difference_spec ha).2,e,unit := s.dom.unit s.source ha]
  exact ipra_chain [← spec,e,unit]

theorem ClassHom.fixed_factor (s : ClassHom M x p p k k σ)
    (ha : p.Active M x a) (hb : p.Active M x b)
    (eq : (inst2 (p.difference k σ) a (var 0) ≐
      inst2 (p.difference k σ) b (var 0)) ∈ theory M x) :
    ∃ u, p.Active M x u ∧ (inst2 σ u (var 0) ≐ u) ∈ theory M x ∧
      (p.times k b u ≐ a) ∈ theory M x := by
  obtain ⟨hu,prod⟩ := s.dom.divide_spec s.source hb ha
  refine ⟨_,hu,(s.difference_one_iff hu).mp ?_,prod⟩
  have hp : p.Active M x p.principal :=
    ipra_fact [ord := s.source] => (class_list ord (order_ideal ord)).andE₂.andE₁
  have f := s.difference_hom
  refine s.dom.cancel_left s.source (f.active hb) (f.active hu) hp ?_
  ipra_derive [step := f.mul hb hu,prod,eq,unit := s.dom.unit s.source (f.active hb)]
  exact ipra_chain [← step,congrInst2 (p.difference k σ) prod (.eqRefl _),eq,← unit]

#print axioms ClassHom.difference_one_iff
#print axioms ClassHom.fixed_factor

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
