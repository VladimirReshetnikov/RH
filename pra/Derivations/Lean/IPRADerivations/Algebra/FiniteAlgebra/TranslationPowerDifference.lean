import IPRADerivations.Algebra.FiniteAlgebra.TranslationPowerReduction

/-! # Separating powers by their differences modulo an image -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F J : PTm 2}
variable {g n i j u v : PTm 1}

theorem NormCycle.difference (h : NormCycle M x p F J g n) (l : Group M x p)
    (f : Hom M x p F) (hj : lt j n ∈ theory M x)
    (hu : lt u p.size ∈ theory M x) (hv : lt v p.size ∈ theory M x)
    (leij : le i j ∈ theory M x)
    (eq : (p.mul (read J i) (read F u) ≐ p.mul (read J j) (read F v)) ∈ theory M x) :
    lt (monus j i) n ∈ theory M x ∧
      (p.mul (read J (monus j i)) (read F v) ≐ read F u) ∈ theory M x := by
  let k := monus j i
  refine ⟨ipra_fact [hj] => lt_of_le_of_lt (Common.monus_le_self j i) hj,
    l.cancel_left (l.closed (h.into k) (f.into hv)) (f.into hu) (h.into i) ?_⟩
  ipra_derive [leij,eq,a := h.toPowers.add l h.valid i k,
    b := l.assoc (h.into i) (h.into k) (f.into hv)]
  have e := (congrInst2 J (eq_add_of_le leij) (.eqRefl (var 0))).eqTrans a
  exact ipra_chain [← b,congrInst3 p.op e.eqSymm (.eqRefl (read F v)) (.eqRefl (var 0)),← eq]

theorem NormCycle.separate (h : NormCycle M x p F J g n) (l : Group M x p)
    (f : Hom M x p F)
    (gap : ∀ {k u v}, lt k n ∈ theory M x → lt u p.size ∈ theory M x →
      lt v p.size ∈ theory M x → (p.mul (read J k) (read F v) ≐ read F u) ∈ theory M x →
      (k ≐ zero) ∈ theory M x)
    (hi : lt i n ∈ theory M x) (hj : lt j n ∈ theory M x)
    (hu : lt u p.size ∈ theory M x) (hv : lt v p.size ∈ theory M x)
    (eq : (p.mul (read J i) (read F u) ≐ p.mul (read J j) (read F v)) ∈ theory M x) :
    (i ≐ j) ∈ theory M x := by
  have cases : (lt i j ⋎ le j i) ∈ theory M x := by
    ipra_derive []
    exact lt_or_le i j
  rcases mem_or_iff.mp cases with ltij | leji
  · have leij := ipra_fact [ltij] => le_of_lt ltij
    obtain ⟨hk,e⟩ := h.difference l f hj hu hv leij eq
    have back : le j i ∈ theory M x := gap hk hu hv e
    exact ipra_fact [leij,back] => le_antisymm leij back
  · have rev := ipra_fact [eq] => eq.eqSymm
    obtain ⟨hk,e⟩ := h.difference l f hi hv hu leji rev
    have back : le i j ∈ theory M x := gap hk hv hu e
    exact ipra_fact [leji,back] => le_antisymm back leji

#print axioms NormCycle.difference
#print axioms NormCycle.separate

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
