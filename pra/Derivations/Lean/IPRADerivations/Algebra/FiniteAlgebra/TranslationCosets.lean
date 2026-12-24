import IPRADerivations.Algebra.FiniteAlgebra.TranslationTable

/-! # Cosets of a subgroup given by a bounded list -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G U V : PTm 2}
variable {a b i j k r s u v w B c : PTm 1}

structure Group (M : PRAModel) (x : M.V) (p : TranslationTable) : Prop extends Laws M x p where
  assoc : ∀ {a b c}, lt a p.size ∈ theory M x → lt b p.size ∈ theory M x →
    lt c p.size ∈ theory M x → (p.mul (p.mul a b) c ≐ p.mul a (p.mul b c)) ∈ theory M x
  comm : ∀ {a b}, lt a p.size ∈ theory M x → lt b p.size ∈ theory M x →
    (p.mul a b ≐ p.mul b a) ∈ theory M x

/-- The list of subgroup elements may have repeated entries. -/
structure Subgroup (M : PRAModel) (x : M.V) (p : TranslationTable) (G : PTm 2) (B : PTm 1) :
    Prop where
  into : ∀ {i}, lt i B ∈ theory M x → lt (read G i) p.size ∈ theory M x
  identity : ∃ i, lt i B ∈ theory M x ∧ (read G i ≐ p.e) ∈ theory M x
  product : ∀ {i j}, lt i B ∈ theory M x → lt j B ∈ theory M x →
    ∃ k, lt k B ∈ theory M x ∧ (read G k ≐ p.mul (read G i) (read G j)) ∈ theory M x
  inverse : ∀ {i}, lt i B ∈ theory M x →
    ∃ j, lt j B ∈ theory M x ∧ (p.mul (read G i) (read G j) ≐ p.e) ∈ theory M x

def Related (M : PRAModel) (x : M.V) (p : TranslationTable) (G : PTm 2) (B a b : PTm 1) : Prop :=
  ∃ i, lt i B ∈ theory M x ∧ (p.mul a (read G i) ≐ b) ∈ theory M x

theorem Subgroup.refl (s : Subgroup M x p G B) (l : Group M x p) (ha : lt a p.size ∈ theory M x) :
    Related M x p G B a a := by
  obtain ⟨i,hi,e⟩ := s.identity
  refine ⟨i,hi,?_⟩
  ipra_derive [e,u := l.right ha]
  exact (congrInst3 p.op (.eqRefl a) e (.eqRefl (var 0))).eqTrans u

theorem Related.symm (h : Related M x p G B a b) (l : Group M x p)
    (s : Subgroup M x p G B) (ha : lt a p.size ∈ theory M x) : Related M x p G B b a := by
  obtain ⟨i,hi,e⟩ := h
  obtain ⟨j,hj,inv⟩ := s.inverse hi
  refine ⟨j,hj,?_⟩
  ipra_derive [e,inv,t := l.assoc ha (s.into hi) (s.into hj),u := l.right ha]
  exact (congrInst3 p.op e.eqSymm (.eqRefl _) (.eqRefl (var 0))).eqTrans
    (t.eqTrans ((congrInst3 p.op (.eqRefl a) inv (.eqRefl (var 0))).eqTrans u))

theorem Related.trans (h : Related M x p G B a b) (h' : Related M x p G B b c)
    (l : Group M x p) (s : Subgroup M x p G B) (ha : lt a p.size ∈ theory M x) :
    Related M x p G B a c := by
  obtain ⟨i,hi,e⟩ := h
  obtain ⟨j,hj,f⟩ := h'
  obtain ⟨k,hk,g⟩ := s.product hi hj
  refine ⟨k,hk,?_⟩
  ipra_derive [e,f,g,t := l.assoc ha (s.into hi) (s.into hj)]
  exact (congrInst3 p.op (.eqRefl a) g (.eqRefl (var 0))).eqTrans
    (t.eqSymm.eqTrans ((congrInst3 p.op e (.eqRefl _) (.eqRefl (var 0))).eqTrans f))

#print axioms Subgroup.refl
#print axioms Related.symm
#print axioms Related.trans

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
